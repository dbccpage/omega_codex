# TS FRONTIER — Selective source cards for Gemini Hydrogen

These are contextual evidence, not autonomous proof authority. Attach the relevant card at each triplet; the walk master prompt governs. All source identifiers below refer to actual files supplied in this chat. The repo revision/path mapping for the historical Two Ships sources is reported by the consolidated record, not independently retrieved. No new Lean compilation, live model calls or independent code replay was performed in preparing these cards. Source excerpts retain original declarations, with line endings normalized; snippets that omit proof bodies or dependencies are not standalone buildable code.

## Source manifest

- L: `OneConstant(6).lean` — SHA-256 `3eb6624da5a0a1489ebc3e24469e59c94982a7882e384639b7bb37292873292c`; 861 lines.
- T: `two_ship_qmgr(1).md` — SHA-256 `433b49e7c96e0806abde1ac8668b93da2b017ca396311f28a83764227ca90474`; 7209 lines.
- P: `two_ship_qmgr_2(2).md` — SHA-256 `ac10f99f3aded1b9ace5d3c8591aaeae68e2ca8bd425848a968f3f0b4cfda282`; 303 lines.
- A: `Pasted text(20270102-020310).txt` — SHA-256 `cada56e12c1c57e8416e090e6c039521357b6594d5ca0b9866a6066f11d74479`; 906 lines.
- R: `001_research_record.md` — SHA-256 `9079e58b7609204b120152adc880202a05ae112088a396eec759f3f029c495db`; 187 lines.
- Y: `004_next_50.yaml` — SHA-256 `de640567c0ce1774cefe64fe2d73e2ac4bd9d5845601bcede6ba8342056e37f8`; 3509 lines.

Canonical historical home reported in R: `experiments/sg0/walks/two_ships_walks/`; R reports base bb57ce990d13198a747097c7842af6e44b833442. A is the supplied manual ANA-301 walk transcript, not a new checked version of the paper. The paper was originally discussed at c4688d33bc459024c18e9697f708ad55946aa34a. Muse should resolve the current repository paths and revision when building live cards; never infer that a supplied attachment is the latest branch.

## Card R — records, projection, future faithfulness, finite closure

**Core demand:** for q:X→Q and demand d, d factors through q iff q(x)=q(y) implies d(x)=d(y). For a partial move m, to descend to q(X), require enabledness equivalence on fibers and equal output classes whenever both are enabled. If q is surjective the induced move is unique. Current demand sufficiency does not establish these conditions for future moves. The fiber pair violating either condition is the obstruction certificate.

D1 finite leg split: the historical report records the Nat^4 witness and the fact that one bit separating a pair does not necessarily factor the whole demand (control z=(5,5,3,5)). Read the actual D1 checker/Lean in the repo before reproducing it. Equal-split control removes the specified obstruction. A portable future observation closure starts from a finite-dimensional span V0 and adjoins all declared response pullbacks T_j(V). Strict dimension growth bounds iterations by dim(E)−dim(V0). A plateau is terminal only for the tested move family.
**Exact supplied-source excerpt: T, lines 423–435 (line endings normalized).**

```text
Turning gravity off is not the same mathematical operation as retaining gravity while forgetting some of its observable effects.

Likewise, taking a classical limit is not necessarily equivalent to compressing a quantum comparison.

We need to distinguish:

| Operation | What it does |
|---|---|
| Projection | Forgets distinctions within a fixed model. |
| Limit | Changes a parameter or family of models. |
| Approximation | Discards sufficiently small contributions. |
| Intervention | Changes the system under declared terms. |
| Change of presentation | Re-expresses retained comparisons. |
```

**Exact supplied-source excerpt: T, lines 3659–3693 (line endings normalized).**

```python
def exact_rank_Q(rows):
    M = [list(r) for r in rows]; m, n, rk = len(M), len(M[0]), 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if M[r][col] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = Fraction(1) / M[rk][col]
        M[rk] = [x * inv for x in M[rk]]
        for r in range(m):
            if r != rk and M[r][col] != 0:
                f = M[r][col]; M[r] = [M[r][c] - f * M[rk][c] for c in range(n)]
        rk += 1
    return rk

def hvec_Q(M):
    n = len(M); v = [M[r][r].re for r in range(n)]
    for r in range(n):
        for c in range(r+1, n): v.extend([M[r][c].re, M[r][c].im])
    return v

def closure_exact(V0_mats, U_list):
    basis, rows = [], []
    for M in V0_mats:
        v = hvec_Q(M)
        if exact_rank_Q(rows + [v]) > len(rows): rows.append(v); basis.append(M)
    dims, k = [len(basis)], 0
    while True:
        added, cur = False, list(basis)
        for U in U_list:
            Uh = dag(U)
            for M in cur:
                M2 = mul(mul(Uh, M), U); v = hvec_Q(M2)
                if exact_rank_Q(rows + [v]) > len(rows): rows.append(v); basis.append(M2); added = True
        if not added: return k, dims
        dims.append(len(basis)); k += 1
```


The Python excerpt requires the transcript's Fraction, Qi, dag and mul helpers and nonempty compatible matrices. It is not an executable standalone file. Muse can insert the supporting definitions if actually needed. Existing proposed Lean obsClosure_stabilizes and universal_future_descent in T 4809–4820 contain sorry: proof targets, not kernel-checked results.

**Registry targets:** ANA-000-ALEPH, ANA-004-SYMBOLGAME, ANA-008-DDC, ANA-010-NORMAL-FORMS, ANA-012-LGGR, ANA-013-CODA, ANA-021-PROJ-OBS. Actual Phi_1/Gamma_2/Xi definitions are not in these extracted declarations: bind from source before use, otherwise UNBOUND.

## Card J — joint comparison/response and finite limits

The actual Lean source provides Party, loop, defect, Obeys, JacobiAt. Reuse these rather than invent another algebra. The following excerpts are source declarations; their earlier successful Lean build was reported, not independently rerun.
**Exact supplied-source excerpt: L, lines 34–41 (line endings normalized).**

```lean
structure Party (k A : Type*) [CommRing k] [AddCommGroup A] [Module k A] where
  cmp : A →ₗ[k] A →ₗ[k] A
  rsp : A →ₗ[k] A →ₗ[k] A
  cmp_comm : ∀ a b, cmp a b = cmp b a
  rsp_anti : ∀ a b, rsp a b = -rsp b a
  leibniz : ∀ a b c, rsp a (cmp b c) = cmp (rsp a b) c + cmp b (rsp a c)

namespace Party
```

**Exact supplied-source excerpt: L, lines 46–46 (line endings normalized).**

```lean
def loop (P : Party k A) (c a x : A) : A := P.cmp c (P.cmp a x) - P.cmp a (P.cmp c x)
```

**Exact supplied-source excerpt: L, lines 63–71 (line endings normalized).**

```lean
def defect (l : k) (x d y : C) : C := P.loop x d y + l • P.rsp (P.rsp x d) y

/-- `z` obeys the constant `l` against every comparison of the whole party.
For `l = 0` this says that comparing with `z` is order-free: `z` is classical. -/
def Obeys (l : k) (z : C) : Prop := ∀ x y, P.defect l z x y = 0

/-- Jacobi, weighted by `l`, so that it is no condition at all when `l = 0`. -/
def JacobiAt (l : k) : Prop := ∀ a b c,
  l • (P.rsp (P.rsp a b) c + P.rsp (P.rsp b c) a + P.rsp (P.rsp c a) b) = 0
```

**Declaration excerpt: L, lines 191–192, proof body omitted.**

```lean
theorem pair_kills_defect {l : k} (hJ : P.JacobiAt l) {n m : C} (hn : P.Obeys l n)
    (hm : P.Obeys l m) (x d v : C) : P.defect l x d (P.cmp (P.rsp n m) v) = 0
```

**Declaration excerpt: L, lines 204–205, proof body omitted.**

```lean
theorem whole_party_obeys {l : k} (hJ : P.JacobiAt l) {n m : C} (hn : P.Obeys l n)
    (hm : P.Obeys l m) (hs : ∀ y, ∃ v, P.cmp (P.rsp n m) v = y) (z : C) : P.Obeys l z
```

**Declaration excerpt: L, lines 223–226, proof body omitted.**

```lean
theorem constants_agree {l l' : k} (hJ : P.JacobiAt l) (hJ' : P.JacobiAt l') {n m n' m' : C}
    (hn : P.Obeys l n) (hm : P.Obeys l m) (hs : ∀ y, ∃ v, P.cmp (P.rsp n m) v = y)
    (hn' : P.Obeys l' n') (hm' : P.Obeys l' m') (hs' : ∀ y, ∃ v, P.cmp (P.rsp n' m') v = y)
    (a b c : C) : (l - l') • P.rsp (P.rsp a b) c = 0
```

**Declaration excerpt: L, lines 343–348, proof body omitted.**

```lean
theorem internal_constants_agree (h2 : ∀ x : C, (2 : k) • x = 0 → x = 0) {l l' : k}
    {u q p Q S : C} (hu : ∀ x, P.cmp u x = x)
    (hqp : P.rsp q p = u) (hQS : P.rsp Q S = u)
    (c1 : P.rsp q Q = 0) (c2 : P.rsp q S = 0) (c3 : P.rsp p Q = 0) (c4 : P.rsp p S = 0)
    (hq : P.defect l (P.cmp q q) p p = 0) (hQ : P.defect l' (P.cmp Q Q) S S = 0) :
    (l - l') • u = 0
```

**Declaration excerpt: L, lines 524–526, proof body omitted.**

```lean
theorem FiniteResponse.constant (H : FiniteResponse P A K l q p u) (hJ : P.JacobiAt l) {l' : k}
    {Q S : C} (hQS : P.rsp Q S = u)
    (hQ : P.defect l' (P.cmp Q Q) S S = 0) : (l - l') • u = 0
```

**Declaration excerpt: L, lines 551–553, proof body omitted.**

```lean
theorem no_finite_pair {k C : Type*} [Field k] [CharZero k] [AddCommGroup C] [Module k C]
    [FiniteDimensional k C] [Nontrivial C] (P : Party k C) {u : C}
    (hu : ∀ x, P.cmp u x = x) (q p : C) : P.rsp q p ≠ u
```

**Exact supplied-source excerpt: L, lines 407–419 (line endings normalized).**

```lean
structure FiniteResponse (P : Party k C) (A K : Set C) (l : k) (q p u : C) : Prop where
  two : ∀ x : C, (2 : k) • x = 0 → x = 0
  unit : ∀ x, P.cmp u x = x
  hq : q ∈ A
  hp : p ∈ A
  pair : P.rsp q p = u
  rsp_mem : ∀ a ∈ A, ∀ b ∈ A, P.rsp a b ∈ A
  inside : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, P.defect l a b c = 0
  prim : ∀ a ∈ A, ∃ c ∈ A, P.rsp c p = a
  silent : ∀ a ∈ A, ∀ n ∈ K, P.rsp a n = 0
  surj : ∀ x, ∃ y, P.rsp q y = x
  span : Submodule.span k {x | ∃ n ∈ K, ∃ a ∈ A, x = P.cmp n a} = ⊤

```

**Exact supplied-source excerpt: L, lines 517–520 (line endings normalized).**

```lean
theorem FiniteResponse.whole (H : FiniteResponse P A K l q p u) (hJ : P.JacobiAt l) (z : C) :
    P.Obeys l z :=
  P.whole_party_obeys hJ (H.obeys H.hq) (H.obeys H.hp)
    (fun y => ⟨y, by rw [H.pair, H.unit]⟩) z
```


**Controls:** Given Leibniz, [rsp(q,-), cmp(p,-)] = identity if rsp(q,p) = unit. In finite dimension over char 0 the trace contradiction excludes this pair. Finite clocks necessarily require a different formulation. In an algebra with {q,p}=1, x=κ exp(p) obeys repeated {q,x}=x, refuting the implication from perturbative small parameter to local nilpotence. Tilting the comparison as in L 365–396 yields a mixed-compatibility countermodel but the prior review found a Jordan identity violation; do not claim that countermodel covers Jordan algebras. The weaker internal_constants_agree has four zero cross-response hypotheses and two local compatibility tests; equality of λ does not give every mixed identity.

**Quartic control:** Pauli X,Y falsifies the central-only formula G=-3λ C² for noncentral C={A,B}. T 6688–6694 reports corrected identity, under global W=0 and 2 invertible:
G(A,B)=-λ(3 C²+2 A∘{C,B}−2 B∘{C,A}).
No finite exact unit bracket may be used to transfer the central formula. In a reduced associative subalgebra closed under response, global nonzero λ plus appropriate scalar assumptions and no square-zero elements can freeze the internal bracket. A nilpotent algebra is a negative control. Audit the exact hypotheses rather than rely on the phrase "classical center."

**Selection control:** Same static algebra, H=0 versus H=σ_z. Three-level H=diag(0,1,g) gives a family of different gap ratios even without absolute rate units (allow relabeling and time rescaling when claiming inequivalence). Given sufficient witnessed drift, reconstruct H modulo elements invisible to the bracket (scalars for the usual full matrix algebra), not from static algebra alone.

**Registry targets:** ANA-300-TFQM, ANA-302-QM-COMPUTATION, ANA-310-MUB6, ANA-311-MAJORANA, ANA-320-FSP. These are owner/reading pointers, not a claim that a single theorem already unites them.

## Card A — classical action obstruction and admissible repairs

From A, ANA-301 manual walk. Hypotheses: connected open U⊂R^d, stationary real V, m>0, flat launch-momentum weight, local regular direct branch before caustic. Solve m X''=-∇V(X), X(0)=y, X'(0)=p/m; J=D_pX; a=(det J)^(-1/2) where det J>0. Compute endpoint Laplacian before evaluating x=X(t,y,0). Ω=Δ_x a/a along that ray. Schrödinger residual is proportional to ħ² Ω/(2m) with the wave factor in the chosen convention.
**Exact supplied-source excerpt: A, lines 561–573 (line endings normalized).**

```text
$$\Omega_V(t, y) := \left.\frac{\Delta_x a}{a}\right|_{x = X(t, y, 0)}.$$

1. **First obstruction ($V \in C^4(U)$):** For every $y \in U$, as $t \downarrow 0$,
   $$\Omega_V(t, y) = \mathcal{O}_2(y)\,t^2 + o(t^2), \qquad \mathcal{O}_2(y) = \frac{1}{40m}\,\Delta^2 V(y).$$
2. **Elliptic analyticity upgrade ($V \in C^4(U)$):** If $\Omega_V(t,y) = 0$ for all $y \in U$ and $0 < t < \epsilon_y$, then $\Delta^2 V = 0$ classically on $U$. By elliptic analyticity for the constant-coefficient biharmonic operator $\Delta^2$, $V \in C^\omega(U)$ is automatically real-analytic on $U$, and for each $y \in U$ the map $t \mapsto \Omega_V(t, y)$ extends to an **even real-analytic** function on $(-\delta_y, \delta_y)$ with convergent power series $\sum_{k=1}^\infty \mathcal{O}_{2k}(y)\,t^{2k}$. In particular, once $\mathcal{O}_2 \equiv 0$ on $U$, vanishing of all formal coefficients $\mathcal{O}_{2k}(y) = 0$ ($k \ge 1$) is equivalent to actual exactness $\Omega_V(t, y) = 0$ for $0 < t < \delta_y$.
3. **Second obstruction ($V \in C^5(U)$, or automatically when $\Delta^2 V = 0$):** For every $y \in U$, as $t \downarrow 0$, $\Omega_V(t,y) = \mathcal{O}_2(y)t^2 + \mathcal{O}_4(y)t^4 + o(t^4)$ where, independently of $d \ge 1$,
   $$\mathcal{O}_4(y) = \frac{1}{m^2}\left( -\frac{1}{168}\nabla V \cdot \nabla(\Delta^2 V) + \frac{1}{168}\langle D^2 V, D^2(\Delta V)\rangle + \frac{1}{672}|D^3 V|^2 + \frac{17}{4032}|\nabla \Delta V|^2 \right).$$
   The invariant $(\Delta V)(\Delta^2 V)$ has exact coefficient $0$. Restricting to $d = 1$ gives $\frac{1}{672} + \frac{17}{4032} = \frac{23}{4032}$, recovering ANA-301 eqs. (8)–(9) identically.
   When $\Delta^2 V \equiv 0$ on $U$, $\mathcal{O}_4$ reduces to
   $$\mathcal{O}_4(y)\Big|_{\Delta^2 V = 0} = \frac{1}{4032 m^2}\Big( 24\,\langle D^2 V, D^2(\Delta V)\rangle + 6\,|D^3 V|^2 + 17\,|\nabla \Delta V|^2 \Big),$$
   which is **indefinite** for $d \ge 2$ even on biharmonic polynomials.
4. **Converse (all $d \ge 1$):** If $D^3 V \equiv 0$ on connected $U$, then $V(x) = v_0 + v_1 \cdot x + \frac{1}{2} x^\top M x$ ($M \in \operatorname{Sym}_d(\mathbb{R})$), $X(t, y, p)$ is affine in $p$, $J(t)$ is independent of $p$ and $y$, $a(t, x, y) = (\det J(t))^{-1/2}$ is spatially constant, and every flat-weight direct branch solves $\mathcal{S}\psi = 0$ wherever its trajectory remains in $U$ and $\det J > 0$.

```


The reported d=2 three-coefficient closure and arbitrary-d polynomial rigidity still require independent mathematical audit. In d≥3 general local, analytic/biharmonic rigidity is a live target. A claimed counterexample to two-coefficient rigidity (verify on the open punctured plane) is:

`V=((6-sqrt(6))*x**4 - 36*x**2*y**2 + (6+sqrt(6))*y**4)/(x*x+y*y)**3`.

Extend cylindrically to d≥3 as a control, not a genuinely higher-dimensional example. O2=0 on an open set is different from vanishing at a point; elliptic analyticity is relevant. Differential-algebra finite generation arguments need the correct radical differential ideal hypotheses, powers and a precise translation to analytic solutions. Even existence of finite stabilization does not identify its depth, prove quadratic rigidity, or produce an effective bound.

Finite repair functional G(a)=∑(a_{j+1}−a_j)^2 for a=√ρ, with boundary convention fixed. For a single-site update a_j→a_j+e on a chain interior, with L_j=a_{j-1}−2a_j+a_{j+1}, ΔG=−2L_j e+2e² and Δρ_j=2a_j e+e². Variation limit for a_j≠0: −L_j/a_j. Continuum Fisher term F=(ħ²/8m)∫|∇ρ|²/ρ gives δF/δρ=−ħ² Δ√ρ/(2m√ρ) under appropriate positivity/boundary conditions. This verifies a repair, not uniqueness or its normalization. Ask which comparison/composition laws select it and which countermodels they exclude.

**Registry targets:** ANA-301-QM-FROM-CLASSICAL-ACTION, ANA-300-TFQM; ANA-008-DDC, ANA-005-OPERADS, ANA-006-EIS for methods.

## Card K — action, phase, and the nonlinear common-generator test

In the linearized, conserved-source, fixed-background four-history model, define ΔS=S00+S11−S01−S10 (local branch rephasings cancel); Φ_s=(Φ_AB+Φ_BA)/2=ΔS/ħ, Φ_a=(Φ_AB−Φ_BA)/2. The reported reduced kernel uses

`K[ab,a'b'] = exp(i*((ab-a'b')*Φ_s + (a'b-ab')*Φ_a) - Γ)`

with Γ=(a−a')²Γ_A+(b−b')²Γ_B+(a−a')(b−b')Γ_AB and ρ=K/4. Normalized diagonal, Hermiticity, and positive semidefiniteness are separate requirements. Pure phase action reduction additionally needs phase consistency on cycles modulo 2π and no decoherence; check exact congruences instead of assuming literal real equality. Full kernels may require every cycle, not just one square. The source includes apparatus stress: k_μ T^{μν}=0 is load-bearing for spin-2 on-shell contraction, reported as |Txx−Tyy|²/2+2|Txy|². The source reports positivity and entanglement duality formulas at Γ_AB=0; do not promote to arbitrary influence kernels.

T 5127–5269 gives the weak-field derivation, rivals and open nonlinear threshold. T 6717–6721 corrects an earlier false scalar-antisymmetric-variation formulation; the two contour legs must be distinct. Here is the relevant existing Lean definition excerpt, a mathematical target rather than a verified physical model:
**Exact supplied-source excerpt: T, lines 5352–5363 (line endings normalized).**

```lean
def phiSK (PhiAB PhiBA : ℚ) (a b ap bp : ℚ) : ℚ :=
  (1/2) * (b - bp) * (a + ap) * PhiAB + (1/2) * (a - ap) * (b + bp) * PhiBA

theorem sk_four_cycle_obstruction (PhiAB PhiBA : ℚ) :
    phiSK PhiAB PhiBA 0 0 0 1 + phiSK PhiAB PhiBA 0 1 1 1 +
    phiSK PhiAB PhiBA 1 1 1 0 + phiSK PhiAB PhiBA 1 0 0 0 = PhiAB - PhiBA := by
  simp [phiSK]; ring

/-- 3. Strictly one-way (PhiBA = 0) PT+X_B invariance: forces rho_AB^{PT} ~ rho_AB >= 0. -/
theorem one_way_pt_flip_invariant (PhiAB a b ap bp : ℚ) :
    phiSK PhiAB 0 a b ap bp = phiSK PhiAB 0 a (1 - bp) ap (1 - b) := by
  simp [phiSK]; ring
```


**Frontier:** cross-history relational labels cannot simply be identified by coordinate x when metrics differ. Seek diffeomorphism-invariant comparisons, an observable/state transport, or gauge-invariant integrated functional with apparatus included. A fixed-background result does not establish nonperturbative or even the specified next nonlinear comparison. O(G²) is a research benchmark, not a theorem that all QM/GR compatibility necessarily breaks there. Test whether counterterms, choices of relational anchors, regulator and state data alter the result. Direct quantum interactions can reproduce the static phase; retain operational rivals.

**Registry targets:** ANA-200-SR-GR, ANA-301-QM-FROM-CLASSICAL-ACTION, ANA-300-TFQM, ANA-012-LGGR, ANA-013-CODA.

## Card P — nonlinear constraint closure, presentation transport, anomaly and dynamics

Exact supplied Lean declaration for trace identity (note the residual s term; do not drop it without hypotheses):
**Declaration excerpt: L, lines 619–626, proof body omitted.**

```lean
theorem obstruction_is_coboundary {k R ι : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [Fintype ι] (v : ι → Derivation k R R) (f : ι → ι → ι → R) (s : ι → ι → ι → ι → R)
    (anti : ∀ a b c, f a b c = -f b a c)
    (jac : ∀ a b c d, v a (f b c d) + v b (f c a d) + v c (f a b d)
      + ∑ e, (f b c e * f a e d + f c a e * f b e d + f a b e * f c e d) = s a b c d)
    (a b : ι) :
    ∑ c, v c (f a b c) = -(v a (∑ c, f b c c) - v b (∑ c, f a c c)
      - ∑ e, f a b e * ∑ c, f e c c) + ∑ c, s a b c c
```

**Declaration excerpt: L, lines 650–652, proof body omitted.**

```lean
theorem one_strength_iff {k ι ρ : Type*} [Field k] [Fintype ι] (R : Matrix ρ ι k) :
    (∀ κ : ι → k, R.mulVec κ = 0 → ∀ i j, κ i = κ j) ↔
      ∀ κ : ι → k, R.mulVec κ = 0 → κ ∈ Submodule.span k {(1 : ι → k)}
```


Exchange rank (over a field): if R·1=0 and n≥1, rank R=n−1 iff ker R=span{1}; R=(1,1,−2) and κ=(1,3,2) satisfy both conservation equations yet unequal strengths. Does not prove the source itself is conserved. The ADM-like family
H=(A π^{ij}π_{ij}+B π²)/√g+C√g R+Λ√g
has reported conditional B=−A/(d−1) in the stated ansatz for d>1 and with appropriate nondegenerate kinetic/curvature terms and target algebra. C=0 is a negative control. This fixes neither the numerical coupling nor the full set of possible dynamical laws.

Presentation repair test (P 60–160): on 1+xy>0, C1=p_x, C2=(1+xy)p_y. Weyl ordered D1=−iħ ∂x, D2=−iħ[(1+xy)∂y+x/2]. The reported bracket is [D1,D2]/(iħ)=−y/(1+xy) D2+iħ/[2(1+xy)], forcing trivial common local kernel. Replace D2 by multiplication by (1+xy)^(-1/2) on both sides to obtain −iħ∂y. This repairs the classical presentation but is not an intertwiner of the failed quantum kernel. In the trace-repaired momentum-linear family, a generator change by Λ(q) has proposed |det Λ|^(-1/2) state transport; off-diagonal general proof remained an outstanding item in R.

Formal torsion example: ħ²·1 in the failed generated left ideal, while 1 is not in its proper classical counterpart. Test ħ-saturation, properness, physical-state existence and equivalence of different lifts separately. Circle p+ħθ demonstrates nontrivial global holonomy: local gauge removal does not guarantee periodic solutions. The general finite first-class nonlinear local uniqueness claim in P 250–260 is reported, not established by these excerpts.

Virasoro benchmark: reported matter term D(m³−m)/12, constraint/ghost term (m−13m³)/6, shift term 2am. Cubic and linear coefficient cancellation yields D=26,a=1 **for these specific bosonic-string contributions/conventions**, not general gravity. This does not prove there is a surviving nonzero anomaly in 3+1 GR. No assumed cyclic trace for infinite-dimensional operators or regulator traces. The reported vanishing Moyal correction in a specified ultralocal quadratic kinetic + configuration-potential lattice model is not a rule for arbitrary momentum-quadratic symbols. Audit first- and higher-order terms with their actual regulator.

**Registry targets:** ANA-013-CODA, ANA-020-FIN-OBS-CALC, ANA-021-PROJ-OBS, ANA-200-SR-GR, 000-APEIRON.

## How to pass one card during a manual AI Studio walk

Send the current step and mode; paste the current ledger including numeric data and dependencies; attach only card(s) relevant to the itinerary. Tell Gemini which exact excerpt is a declared premise and which is an unverified prior claim. For actual proof development extract missing dependencies, tests and implementation from the current repository if accessible, or attach their exact bytes. Request UNBOUND if absent. Do not let an unsupported source reference default to a plausible invented API.

For every mathematical result keep a separate owner dispatch:
- domain theorem/counterexample and assumptions;
- general mathematical method and limits;
- typed operad (input/output/preconditions/verification);
- antibody (bad inference and concrete witness);
- LFIR shape candidate (typed bindings, proof obligations and expected distinctions);
- next prompt candidate with source requirements.

No imported code has been run or newly certified in this context card preparation. The cards do not modify the original files.
