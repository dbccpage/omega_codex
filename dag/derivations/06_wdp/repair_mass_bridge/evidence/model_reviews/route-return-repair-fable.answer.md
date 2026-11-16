Nothing below was machine-run: the counts are hand-derived from a stated formula and the Lean statements are shapes, not compiled. Several terms in the scenario are under-specified, so the readings are fixed first.

## 0. Readings (assumptions)

- **Site and report.** S is a finite set of sites and ρ : S → Bool is a total function, one value per site.
- **Label change.** (s,b) ↦ (s,¬b) on S×Bool is a free involution. It lives on S×Bool, not on S, and gives no pairing of sites.
- **Pairings.** A and B are supplied functions on one carrier X with A²=B²=id and Ax≠x, Bx≠x.
- **Phase anchor.** A map φ : X → Bool with φ(Ax)=φ(Bx)=¬φ(x), or equivalently one base point per ⟨A,B⟩-orbit.
- **Cycles.** Cycle i runs r → v along arc Pᵢ and v → r along arc Qᵢ. Edge e : u→u′ has claim cₑ ∈ ℤ and price wₑ ∈ ℕ. A potential p changes the claim to the residual ρₑ = cₑ − (p(u′) − p(u)). Sector cost is Σ wₑ|ρₑ|.
- **Sector abs-circulation.** κᵢ, the separate minimum of sector i's cost.

## 1. Carrier layer: links, quotient, anchor

**Link congruence.** Let ≈ be the least equivalence containing the links and closed under A and B. It is valid iff x ≉ Ax and x ≉ Bx for all x. Then Ā, B̄ are free involutions on X/≈, and every result of §2 applies to the quotient.

**Anchor.** Validity does not mention φ, so it can be checked with or without an anchor.
- Anchor unavailable: a phase on X/≈ still exists (by Lemma 1 below), but as a proposition only. There are 2^(number of orbits) of them and none is selected.
- Anchor supplied: φ descends iff every link joins equal phases. Inside one ⟨A,B⟩-orbit a valid link does this automatically, again by Lemma 1 applied in the quotient. Across orbits it is an extra premise.
- Countermodel: X={0,1,0′,1′}, A=B swapping within each copy, φ(0)=φ(0′)=false, link 0~1′. This forces 1~0′; the quotient is valid with two classes, but φ does not descend.

**Report as anchor.** ρ serves as an anchor only if ρ(Ax)≠ρ(x) and ρ(Bx)≠ρ(x) are checked; they do not follow from totality.

**Comparison.** Deciding any of this needs Fintype X, DecidableEq X, and A, B, links as functions. An existence statement about pairings gives nothing to evaluate.

## 2. T = B∘A

### Equivalences

- **T = id ⇔ A = B.** If BAx=x for all x, put x:=Ay to get By=Ay. Conversely BAx=AAx=x. Only A²=id is used.
- **T² = id ⇔ AB = BA ⇔ T = T⁻¹ ⇔ B maps A-pairs to A-pairs.** From BABA=id apply B: ABA=B; put x:=Ay: AB=BA. Conversely BABA=BBAA=id. Both involutions are used; freeness is not.

### Lemma 1 (the candidate is correct)

If Ax = Tᵐx for some m ∈ ℤ, then A or B has a fixed point.

Proof. ATA = ABAA = AB = T⁻¹, so ATᵏ = T⁻ᵏA. Also TA = B.
- m=2k: let y=Tᵏx. Then Ay = T⁻ᵏAx = Tᵏx = y.
- m=2k+1: let y=Tᵏ⁺¹x. Then By = TAy = T·T⁻ᵏ⁻¹·T²ᵏ⁺¹x = Tᵏ⁺¹x = y. ∎

So for free A, B, every T-orbit O is disjoint from A(O), and A(O) is itself a T-orbit of the same length, traversed backwards.

### Sharp bound

T⁴x=x and T²x≠x force the orbit to have exactly 4 points (Tx=x or T³x=x would each give Tx=x, hence T²x=x). With Lemma 1 and injectivity of A, the eight points Tⁱx, ATⁱx (i<4) are distinct. So **|X| ≥ 8**, and in general an orbit of exact size n forces |X| ≥ 2n.

### Attained model (|X|=8)

On Fin 8 take A = (01)(23)(45)(67) and B = (12)(34)(56)(70).

| x | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Ax | 1 | 0 | 3 | 2 | 5 | 4 | 7 | 6 |
| Tx = B(Ax) | 2 | 7 | 4 | 1 | 6 | 3 | 0 | 5 |

T = (0 2 4 6)(1 7 5 3). T² swaps 0↔4, 2↔6, 1↔5, 3↔7 with no fixed point, and T⁴=id. A maps {0,2,4,6} onto {1,3,5,7}.

### Alternative construction (doubling)

For any permutation τ of O, put X = O×Bool with
- A(o,b) = (o,¬b), the pure label change;
- B(o,true) = (τo,false) and B(o,false) = (τ⁻¹o,true).

Then T is τ on the false layer and τ⁻¹ on the true layer. Taking τ a 4-cycle gives the 8-point model again. Conversely, any (X,A,B) with a supplied phase φ is isomorphic to the doubling of (φ⁻¹(false), T restricted). So the anchor is exactly the data that presents A as a label change.

### Weak-assumption countermodels (|X|=4)

| Premise dropped | A | B | T | Result |
|---|---|---|---|---|
| B free | (01)(23) | (12), fixing 0 and 3 | (0 2 3 1) | 4-orbit on 4 points; A(O)=O |
| A free | k↦−k on ℤ/4 | k↦1−k | k↦k+1 | 4-orbit on 4 points |
| A self-inverse | k↦k+1 | k↦k+2 | k↦k+3 | 4-orbit on 4 points; both maps free |

### Checks over finite matchings

Fix A on 2m points. The number of B whose alternating cycles with A have half-lengths λ is (number of set partitions of the m A-pairs with block sizes λ) × ∏ 2^(ℓ−1)(ℓ−1)!. T then has two ℓ-cycles per block.

| \|X\| | matchings | B per A, by λ | T=id | T²=id | has a 4-orbit |
|---|---|---|---|---|---|
| 2 | 1 | (1):1 | 1 | 1 | 0 |
| 4 | 3 | (1,1):1, (2):2 | 1 | 3 | 0 |
| 6 | 15 | (1³):1, (2,1):6, (3):8 | 1 | 7 | 0 |
| 8 | 105 | (1⁴):1, (2,1,1):12, (2,2):12, (3,1):32, (4):48 | 1 | 25 | 48 |

Row sums are 1, 3, 15, 105, as required. Over ordered pairs (A,B) on 8 points: 105 have T=id, 2625 have T²=id, and 5040 of 11025 have a 4-orbit. There are none on 2, 4 or 6 points, and odd carriers admit no free involution. A brute-force enumeration should reproduce these numbers.

### Condition, observation, selection

- **Condition** (a proposition): ∃x, T⁴x=x ∧ T²x≠x. Equivalently, A∪B has an alternating 8-cycle. The set of such x has size divisible by 8.
- **Observation:** needs a supplied x, decidable equality, and evaluations of A and B. It is not stable under valid quotients of the 8-model:
  - link 0~4 gives 4 classes with T̄²=id and T̄≠id;
  - link 0~2 or 0~6 gives 2 classes with T̄=id;
  - link 0~odd is invalid (0~1 and 0~7 are pairs; 0~3 forces 1~2; 0~5 forces 6~7).
- **Selection:** the 8-model's automorphism group, generated by i↦i+2 and i↦1−i, has order 8 and acts simply transitively. So no point, no orbit among {O, A(O)}, and no direction can be chosen invariantly (A conjugates T to T⁻¹). A base point must be supplied.

## 3. Two cycles sharing r and v

**Carrier change.** In A∪B every vertex has degree 2, and a link congruence that identifies one vertex of two alternating cycles folds the whole cycles together. Two cycles meeting in exactly {r,v} are therefore not a valid link quotient. This section uses a plain vertex gluing on separately supplied graph data.

**Signs.** Let d = p(v) − p(r), which is gauge-invariant. With α = Σ_P cₑ and β = −Σ_Q cₑ:
- Σ_P ρₑ = α − d and Σ_Q ρₑ = d − β;
- the holonomy h = α − β = Σ_cycle cₑ does not depend on p;
- reversing an edge negates its claim; reversing the cycle negates h and keeps |h|.

**Dimensions.** The potential space modulo gauge and interior vertices is one-dimensional (d). The circulation space has dimension 1+1 for the separate cycles, 2 when glued at r only, and 3 when glued at r and v. The new dimension is the cross cycle P₂∪Q₁, with holonomy α₂−β₁.

### Arc reduction (virtual closing edge)

For an arc with prices wₑ ≥ 0, m = min wₑ, and prescribed endpoint discrepancy D:

min { Σ wₑ|ρₑ| : Σ ρₑ = D } = m·|D|.

Proof. Σ wₑ|ρₑ| ≥ m Σ|ρₑ| ≥ m|Σρₑ|. Equality holds by putting all of D on one minimum-price edge, which is an integral solution. ∎

So the arc may be replaced by one virtual edge r→v with claim α (or −β) and price m.

- **Tied edge prices, m>0:** the optimal residuals are exactly those supported on the minimum-price edges with the weak sign of D. The value is unique; the placement is not.
- **Zero edge price, m=0:** the arc costs 0 for every d and imposes nothing.
- **Premises:** the arc is non-empty, prices are ≥ 0, and interior vertices are private to the arc.
- **Countermodel (shared interior vertex x):** edges r→x (c=0, w=1), x→v (c=0, w=5), r→x (c=2, w=5), x→v (c=−2, w=1). The reduction predicts cost 0 at d=0. The true cost is 6|p(x)| + 6|p(x)−2| ≥ 12.
- **Countermodel (negative price):** the cost is unbounded below.

### One cycle

With a = m(P) and b = m(Q), the sector cost is f(d) = a|d−α| + b|d−β| ≥ min(a,b)·|h|.

| prices | argmin set I | κ = min f |
|---|---|---|
| a > b ≥ 0 | {α} | b·\|h\| |
| b > a ≥ 0 | {β} | a·\|h\| |
| a = b > 0 | [min(α,β), max(α,β)] | a·\|h\| |
| a = b = 0 | ℤ | 0 |

So κ = (minimum price on the whole cycle) × |h|. Breakpoints are integers, so there is no gap between integer and real minima.

**Alternative proof (duality).** Circulations on a cycle are λ·(orientation) with |λ| ≤ wₑ for every edge. Maximising λh gives m|h|, with λ* = m·sgn h.

**Zero-price warning.** When a > b = 0 the sector has κ=0 but still pins d=α. Zero abs-circulation does not mean no constraint.

### Shared interval at separate minima

The feasible set is I₁ ∩ I₂ = [max(lo₁,lo₂), min(hi₁,hi₂)], which may be empty, a point, an interval, or ℤ.

- If it is non-empty, then argmin(f₁+f₂) = I₁∩I₂ and the joint minimum is κ₁+κ₂.
- If it is empty, the joint minimum is attained (some price is positive) and is strictly greater than κ₁+κ₂.

### Fixtures

**F1 (jointly attained).**
- Cycle 1: r→x (c=3, w=2), x→v (2, 5), v→y (−1, 2), y→r (−2, 4).
- Cycle 2: r→v (4, 3), v→z (−1, 1), z→r (0, 1).

| | α | a | β | b | h | I | κ |
|---|---|---|---|---|---|---|---|
| Cycle 1 | 5 | 2 | 3 | 2 | 2 | [3,5] | 4 |
| Cycle 2 | 4 | 3 | 1 | 1 | 3 | {4} | 3 |

- Intersection {4}. Check: F(4) = 2·1 + 2·1 + 3·0 + 1·3 = 7 = κ₁+κ₂.
- A minimiser: p(r)=0, p(v)=4, p(x)=2, p(y)=2, giving residuals (1,0,1,0) on cycle 1.
- Tie on cycle 2: p(z) ∈ {0,1,2,3}, with residuals (3−p(z), p(z)) on the two price-1 edges and cost 3 each time.
- Dual certificate: λ₁=2, λ₂=1, value 2·2 + 1·3 = 7.

**F2 (identification breaks it).** Change the claim on r→v in cycle 2 to 7.
- Now α₂=7, h₂=6, I₂={7}, κ₂=6, and [3,5]∩{7}=∅.
- F(d) = 2|d−5| + 2|d−3| + 3|d−7| + |d−1| takes values F(4)=16, F(5)=14, F(6)=16. The unique minimiser is d*=5.
- Sector costs at d* are (4,10), against separate minima (4,6).
- The optimal dual flow is (P₁,P₂,Q₁,Q₂) = (0,3,2,1) = 0·C₁ + 1·C₂ + 2·(P₂∪Q₁), with value 0 + 6 + 2·4 = 14. Restricted to sector 2 this flow (3 on P₂, 1 on Q₂) is not a circulation.

**F3 (reoptimised split not unique).** Use digons: f₁ = 2|d| + |d+1| and f₂ = 2|d−2| + |d−3|.
- κ₁=κ₂=1, I₁={0}, I₂={2}.
- The joint argmin is {0,1,2} with F=8, and the splits are (1,7), (4,4), (7,1).

**F4 (zero price).** In F1 set w(v→y)=0.
- Then b₁=0, I₁={5}, κ₁=0, and the intersection with {4} is empty.
- The joint minimiser is d*=4 with costs (2,3), against separate minima (0,3).

## 4. Normalised profile: exact premises

Define π = (κ₁,κ₂)/(κ₁+κ₂) ∈ ℚ². This changes carrier from ℤ to ℚ.

**Positive-total premise.** κ₁+κ₂ > 0, i.e. some sector has minimum cycle price > 0 and h ≠ 0. Otherwise π is 0/0 and must not be given a default value.

**Scalar premise.** Both sectors are priced in one ordered scalar unit. Then π is invariant under w ↦ c·w for a single c>0 applied to both sectors.
- A sector-wise scaling (c₁≠c₂) keeps each Iᵢ but changes π.
- An edge-wise scaling can change the minimum-price edges and the Iᵢ themselves.

**Stability theorem.** If I₁∩I₂ ≠ ∅ and the total is positive, then every joint minimiser has sector costs exactly (κ₁,κ₂). So π is independent of:
- the choice of d in I₁∩I₂;
- tied-edge placement;
- gauge;
- cycle reversal;
- a common positive scalar.

The joint dual optimum is λ₁*C₁ + λ₂*C₂, a sum of sector circulations.

**Breakage.** If identifying v₁=v₂ leaves I₁∩I₂ = ∅, reoptimisation:
- raises the total above κ₁+κ₂ (F2);
- uses the cross cycle, so sector circulations no longer exist (F2);
- may leave the sector split undetermined (F3);
- may charge a sector whose κ is 0 (F4).

Gluing at r alone never breaks it, because d₁ and d₂ stay independent.

## 5. Produced, lost, supplied

| Status | Data |
|---|---|
| Produced by repair | κᵢ = mᵢ·\|hᵢ\|; I₁∩I₂; π when the total is > 0 and the minima are jointly attained; sgn hᵢ; the set of minimum-price edges; pairing of T-orbits O ↔ A(O); the bound \|X\| ≥ 2n |
| Lost by aggregation | from κ₁+κ₂: the split; from π: the scale and sgn h; from virtual edges: which tied edge carries the residual and the interior potentials; from the quotient: orbit length (4→2→1); from the orbit as a set: base point and direction |
| Must be supplied | X, A, B, links; anchor or base point; r, v, orientations, claims, prices and their common unit; a selection rule for d and tied edges if one potential is wanted; a selection rule when I₁∩I₂=∅; the profile itself when the total is 0 |

## 6. Lean-shaped propositions (uncompiled)

```lean
variable {X : Type*} (A B : X → X)
open Function

theorem T_id_iff (hA : Involutive A) : B ∘ A = id ↔ A = B := sorry

theorem T_sq_iff (hA : Involutive A) (hB : Involutive B) :
    (B ∘ A) ∘ (B ∘ A) = id ↔ A ∘ B = B ∘ A := sorry

theorem no_meet (hA : Involutive A) (hB : Involutive B)
    (fA : ∀ x, A x ≠ x) (fB : ∀ x, B x ≠ x) (x : X) (i j : ℕ) :
    A ((B ∘ A)^[i] x) ≠ (B ∘ A)^[j] x := sorry

theorem card_ge_eight [Fintype X] (hA : Involutive A) (hB : Involutive B)
    (fA : ∀ x, A x ≠ x) (fB : ∀ x, B x ≠ x) (x : X)
    (h4 : (B ∘ A)^[4] x = x) (h2 : (B ∘ A)^[2] x ≠ x) :
    8 ≤ Fintype.card X := sorry

def A8 : Fin 8 → Fin 8 := ![1,0,3,2,5,4,7,6]
def B8 : Fin 8 → Fin 8 := ![7,2,1,4,3,6,5,0]
example : ∀ x, (B8 ∘ A8)^[4] x = x ∧ (B8 ∘ A8)^[2] x ≠ x := by decide

def A4 : Fin 4 → Fin 4 := ![1,0,3,2]
def B4 : Fin 4 → Fin 4 := ![0,2,1,3]   -- not free
example : (B4 ∘ A4)^[4] 0 = 0 ∧ (B4 ∘ A4)^[2] 0 ≠ 0 := by decide

theorem arc_lower {k} (w ρ : Fin k → ℤ) (m : ℤ) (h0 : 0 ≤ m) (hm : ∀ i, m ≤ w i) :
    m * |∑ i, ρ i| ≤ ∑ i, w i * |ρ i| := sorry

theorem arc_attained {k} (w : Fin k → ℤ) (i₀ : Fin k) (D : ℤ) :
    ∑ i, w i * |(Pi.single i₀ D : Fin k → ℤ) i| = w i₀ * |D| := sorry

def cyc (a b α β d : ℤ) : ℤ := a * |d - α| + b * |d - β|

theorem cyc_lower {a b α β d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b * |α - β| ≤ cyc a b α β d := sorry

theorem cyc_argmin_gt {a b α β d : ℤ} (hb : 0 ≤ b) (h : b < a) :
    cyc a b α β d = b * |α - β| ↔ d = α := sorry

theorem cyc_argmin_tie {a α β d : ℤ} (h : 0 < a) :
    cyc a a α β d = a * |α - β| ↔ min α β ≤ d ∧ d ≤ max α β := sorry

theorem joint_argmin {f₁ f₂ : ℤ → ℤ} {κ₁ κ₂ : ℤ}
    (l₁ : ∀ d, κ₁ ≤ f₁ d) (l₂ : ∀ d, κ₂ ≤ f₂ d) (d : ℤ) :
    f₁ d + f₂ d = κ₁ + κ₂ ↔ f₁ d = κ₁ ∧ f₂ d = κ₂ := sorry

def profile (κ₁ κ₂ : ℚ) (_ : 0 < κ₁ + κ₂) : ℚ × ℚ :=
  (κ₁ / (κ₁ + κ₂), κ₂ / (κ₁ + κ₂))

theorem profile_scale {κ₁ κ₂ c : ℚ} (h : 0 < κ₁ + κ₂) (hc : 0 < c)
    (h' : 0 < c * κ₁ + c * κ₂) :
    profile (c * κ₁) (c * κ₂) h' = profile κ₁ κ₂ h := sorry

example : cyc 2 2 5 3 4 + cyc 3 1 4 1 4 = 7 := by decide    -- F1
example : cyc 2 2 5 3 5 + cyc 3 1 7 1 5 = 14 := by decide   -- F2
example : ∀ d : Fin 3, cyc 2 1 0 (-1) d + cyc 2 1 2 3 d = 8 := by decide  -- F3
```