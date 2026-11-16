## 1. Scope and conventions

Here is a proposed theorem chain using only the brief.

I interpret a **declared oriented integer cycle** as a finite cycle with a specified traversal and integer edge claims. An edge whose stored orientation opposes that traversal contributes the negative of its stored claim. Prices are nonnegative; integer prices suffice, and the mathematics below also works for nonnegative rational or real prices.

I use
\[
r_e=c_e-\bigl(\phi(\operatorname{head}e)-\phi(\operatorname{tail}e)\bigr),
\qquad
\operatorname{cost}(\phi)=\sum_e w_e|r_e|.
\]
Potentials are integer-valued. Reversing the sign convention for the potential just reverses the corresponding relative-potential coordinate.

**Structural hypotheses:**

- The root \(r\) and comparison vertex \(v\) are distinct.
- Each cycle splits into two nonempty \(r\)-\(v\) arcs.
- Arc interiors are disjoint, both within and between the cycles.
- There are no further potential constraints.
- Edges, prices, claims, and sector labels are retained when vertices are identified.

The last two hypotheses are essential for the constructive gluing argument.

One ambiguity in the brief matters: **absolute circulation**, **unweighted absolute residual mass**, and **weighted minimum cost** are different quantities. I distinguish them below rather than assuming they coincide.

---

## 2. Arc reduction, including the virtual closing edge

### Lemma A — Endpoint-constrained arc minimum

Traverse an arc from \(x\) to \(y\). Let

- \(A\in\mathbb Z\) be its signed claim sum;
- \(\Delta=\phi(y)-\phi(x)\);
- \(\mu=\min_e w_e\).

Then
\[
\boxed{\min_{\phi\text{ on the arc interior}}
       \sum_e w_e|r_e|
       =\mu|A-\Delta|.}
\]

This includes \(\mu=0\).

**Proof and construction.** The signed residuals telescope:
\[
\sum_e r_e=A-\Delta.
\]
Consequently,
\[
\sum_e w_e|r_e|
\ge \mu\sum_e|r_e|
\ge \mu|A-\Delta|.
\]
Choose a minimum-price edge. Put the entire discrepancy \(A-\Delta\) on that edge and zero residual on every other edge. Integrating these residual equations constructs integer interior potentials with the prescribed endpoints.

Thus the lower bound is attained, not merely approached.

### Precise virtual-closing-edge version

Add a closing edge from \(y\) to \(x\) with claim \(-\Delta\). The resulting circulation is \(A-\Delta\).

There are two sound interpretations:

1. **Hard closure:** require the virtual edge’s residual to be zero.
2. **Ordinary optimization:** give the virtual edge a price \(H>\mu\).

For the second interpretation, the cycle lower bound strengthens to
\[
\operatorname{cost}\ge
\mu|A-\Delta|+(H-\mu)|r_{\rm close}|.
\]
A construction with zero closing residual attains \(\mu|A-\Delta|\), so every optimum has zero closing residual.

A closing price \(H=\mu\) preserves the optimum value but need not force every optimum to respect the prescribed endpoint difference. A freely optimized **zero-price** closing edge is generally wrong when \(\mu>0\).

---

## 3. Exact interval for each cycle

Fix \(\phi(r)=0\) and write
\[
t=\phi(v).
\]

For cycle \(i\), traverse its first arc from \(r\) to \(v\), and its second arc from \(v\) back to \(r\). Define
\[
A_i=\text{claim sum on the first arc},\qquad
B_i=-\text{claim sum on the second arc},
\]
and let \(a_i,b_i\) be the respective minimum edge prices.

Its signed circulation is
\[
C_i=A_i-B_i.
\]

By Lemma A, the minimum sector cost conditional on \(t\) is
\[
g_i(t)=a_i|t-A_i|+b_i|t-B_i|.
\]

### Lemma B — Two-anchor weighted absolute minimum

For \(a,b\ge0\),
\[
\min_{t\in\mathbb Z}\bigl(a|t-A|+b|t-B|\bigr)
=\min(a,b)|A-B|.
\]

The **entire** integer minimizer set is:

| Price condition | Minimizer set |
|---|---|
| \(a>b\) | \(\{A\}\) |
| \(b>a\) | \(\{B\}\) |
| \(a=b>0\) | \([\min(A,B),\max(A,B)]\cap\mathbb Z\) |
| \(a=b=0\) | \(\mathbb Z\) |

Thus a single zero price and a positive price pin \(t\) to the positive-price anchor. Two zero prices leave \(t\) unrestricted.

Write this interval as \(I_i\), and put
\[
m_i=\min(a_i,b_i)|C_i|
    =\left(\min_{e\in C_i}w_e\right)|C_i|.
\]

### Theorem C — Simultaneous separate minima

The entire feasible set of shared relative potentials attaining **both separate sector minima** is
\[
\boxed{I_1\cap I_2.}
\]

If \(I_i=[L_i,U_i]\), allowing infinite endpoints for \(\mathbb Z\), this is
\[
\boxed{
[\max(L_1,L_2),\,\min(U_1,U_2)]\cap\mathbb Z.
}
\]

It is nonempty exactly when its lower endpoint does not exceed its upper endpoint.

**Constructivity:** choose any integer \(t\) in the intersection, then apply the arc construction four times. Interior disjointness permits the four potentials to be glued.

There are no rounding subtleties: all finite endpoints are integers.

---

## 4. Reoptimization when the intervals do not meet

After identification, the joint problem is
\[
F(t)=g_1(t)+g_2(t).
\]

This is a four-anchor weighted absolute-value problem. It always attains a minimum.

### Lemma D — Weighted-median characterization

For
\[
F(t)=\sum_j p_j|t-z_j|,\qquad P=\sum_jp_j,
\]
with integer anchors and nonnegative prices:

- if \(P=0\), every integer minimizes \(F\);
- if \(P>0\), \(t\) minimizes \(F\) exactly when
  \[
  2\sum_{z_j<t}p_j\le P,
  \qquad
  2\sum_{z_j>t}p_j\le P.
  \]

This gives the complete reoptimized interval, including tied cumulative prices. It also supplies an exact algorithm: sort and combine equal anchors, then find the lower and upper weighted medians.

Moreover,
\[
\min_tF(t)=m_1+m_2
\quad\Longleftrightarrow\quad
I_1\cap I_2\ne\varnothing.
\]
Otherwise the joint optimum is strictly larger.

---

## 5. What “attained absolute circulation” must mean

For a declared cycle, define

\[
A_i^{\rm circ}=|C_i|,
\qquad
E_i(\phi)=\sum_{e\in C_i}|r_e|,
\qquad
K_i(\phi)=\sum_{e\in C_i}w_e|r_e|.
\]

Then
\[
E_i(\phi)\ge A_i^{\rm circ}.
\]

### Lemma E — Equality and zero-price caveat

For a cycle with circulation \(C\),
\[
E(\phi)=|C|
\]
exactly when all traversal-signed residuals have the same weak sign. When \(C=0\), this means every residual is zero.

Let \(\mu=\min_e w_e\). The exact weighted equality conditions are
\[
K=\mu|C|
\iff
\begin{cases}
\displaystyle\sum_e(w_e-\mu)|r_e|=0,\\[2mm]
\mu\bigl(E-|C|\bigr)=0.
\end{cases}
\]

Hence:

- **If \(\mu>0\):** weighted optimality forces sign coherence and permits nonzero residual only on minimum-price edges.
- **If \(\mu=0\):** weighted optimality only forces positive-price residuals to vanish. Zero-price edges can carry cancellations, so \(E>|C|\) is possible.

Therefore weighted optimality does **not**, in general, imply attainment of absolute circulation.

### Exact interval for simultaneous weighted and unweighted attainment

For cycle \(i\), put
\[
H_i=[\min(A_i,B_i),\max(A_i,B_i)]\cap\mathbb Z.
\]

Then:

- \(H_i\) is exactly the set of \(t\) allowing \(E_i=|C_i|\).
- \(J_i:=I_i\cap H_i\) is exactly the set allowing both
  \[
  K_i=m_i,\qquad E_i=|C_i|.
  \]

Thus
\[
\boxed{\text{Both cycles can attain both kinds of minima}
       \iff J_1\cap J_2\ne\varnothing.}
\]

The distinction between \(I_i\) and \(J_i\) matters when both arc minimum prices are zero. Then \(I_i=\mathbb Z\), whereas \(J_i=H_i\).

---

## 6. Stable normalized finite profiles

### General normalization lemma: exact premises

Let \(S\) be a finite sector set and \(x_s\ge0\). Define
\[
X=\sum_{s\in S}x_s.
\]
The normalized profile
\[
N(x)_s=\frac{x_s}{X}
\]
is defined here **only under the premise \(X>0\)**.

For nonnegative finite vectors \(x,y\) with
\[
X>0,\qquad Y:=\sum_sy_s>0,
\]
the exact scalar criterion is
\[
\boxed{
N(x)=N(y)
\iff
\exists\lambda>0,\quad y_s=\lambda x_s\ \text{for every }s.
}
\]
Necessarily \(\lambda=Y/X\).

Neither a zero scalar nor a negative scalar is an acceptable substitute. Zero components must remain zero.

### A. Literal absolute-circulation profile

Take \(x_s=|C_s|\). Its exact positive-total premise is
\[
\sum_s|C_s|>0
\iff
\exists s,\ C_s\ne0.
\]

For fixed declared closed walks, each \(C_s\) is potential-invariant by telescoping. Consequently, this profile is invariant under **every** potential, whether optimal or not.

Identification also preserves it if claims and declared edge traversals are retained. Identification alone cannot change these original circulations.

If a proposed claim says otherwise, it must be changing the sectors, claims, edge multiplicities, or meaning of “profile.”

### B. Profile of attained unweighted residual masses

If all sectors jointly satisfy
\[
E_s(\phi)=|C_s|,
\]
then every such joint attainer has the same normalized mass profile, provided \(\sum_s|C_s|>0\).

For the two-cycle problem, such attainability is characterized by \(H_1\cap H_2\ne\varnothing\); if weighted optimality is also required, use \(J_1\cap J_2\).

### C. Profile of weighted sector minimum costs

Take
\[
m_s=\mu_s|C_s|.
\]
Its exact positive-total premise is
\[
M:=\sum_sm_s>0
\iff
\exists s:\ \mu_s>0\ \text{and}\ C_s\ne0.
\]

If all separate minima are jointly attainable, then every global minimum of the sum has sector cost vector exactly \(m\): every sector cost is at least its own minimum, and equality of the total forces equality in every sector.

Thus the normalized weighted-cost profile is stable, without requiring unique potentials.

It agrees with the normalized absolute-circulation profile exactly when
\[
\mu_s|C_s|=\kappa|C_s|\quad\text{for every }s
\]
for some \(\kappa>0\). Equivalently, all sectors with nonzero circulation have the same strictly positive minimum edge price.

### D. What identification and reoptimization can break

If separate attainment becomes impossible, a reoptimized sector-cost vector has the form
\[
k=m+\delta,\qquad \delta_s\ge0,\qquad \sum_s\delta_s>0.
\]

Assuming \(M>0\), its normalized profile still equals the old one **exactly when**
\[
\boxed{\delta_s=(\lambda-1)m_s\quad\text{for every }s}
\]
for the common scalar
\[
\lambda=\frac{\sum_sk_s}{M}>1.
\]

So incompatibility does not logically force a changed profile. It removes the guarantee; preservation then requires precisely proportional inflation.

For stability across **all** reoptimizers, every optimal cost vector must equal that same proportional vector.

### Small counterexample

Let
\[
g_1(t)=2|t|+|t-1|,
\qquad
g_2(t)=|t-2|+2|t-3|.
\]

Separately,
\[
I_1=\{0\},\quad I_2=\{3\},\quad m=(1,1).
\]
The old normalized cost profile is \((1/2,1/2)\).

After identification, the integer minimizers are \(t=1,2\), with sector costs
\[
(2,5),\qquad(5,2).
\]
The normalized profile changes and is optimizer-dependent.

Nevertheless, the two declared absolute circulations remain \((1,1)\). Their literal normalized circulation profile has not changed.

---

## 7. Suggested formal theorem chain

A useful dependency order is:

1. **Signed traversal/telescoping.**
2. **Residual realization on a path.**
3. **Arc minimum and a constructive witness.**
4. **Virtual-edge equivalence, distinguishing value from minimizer correspondence.**
5. **Two-anchor minimizer interval.**
6. **Gluing independent arc interiors.**
7. **Simultaneous separate-minimum interval.**
8. **Weighted-median reoptimization.**
9. **Unweighted and weighted equality cases.**
10. **Finite normalization and positive-scalar characterization.**
11. **Identification-preservation and incompatibility corollaries.**

Lean-shaped interfaces could look like the following. These are signatures for a proposed API, not claimed compiling code; `Arc` and `TwoCycleSystem` should package the structural hypotheses.

```lean
-- Claims and potentials: ℤ. Prices and costs: ℚ.
-- Arc packages a finite nonempty path and nonnegative prices.

theorem arc_minimum (p : Arc) (t : ℤ) :
    (∀ φ, p.HasEndpoints φ 0 t →
      p.value t ≤ p.cost φ) ∧
    (∃ φ, p.HasEndpoints φ 0 t ∧
      p.cost φ = p.value t)

theorem virtual_close_exact
    (p : Arc) (t : ℤ) (H : ℚ)
    (hH : p.minPrice < H) :
    p.closedMinimum t H = p.value t ∧
    ∀ φ, p.IsClosedMinimizer t H φ →
      p.closingResidual t φ = 0

theorem two_anchor_argmin
    (A B : ℤ) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    argminInt (fun t => a * absQ (t - A) + b * absQ (t - B))
      = twoAnchorInterval A B a b

theorem simultaneous_minima_iff
    (G : TwoCycleSystem) (t : ℤ) :
    G.HasJointSeparateMinimizerAt t ↔
      t ∈ G.sectorInterval 0 ∩ G.sectorInterval 1

theorem weighted_and_abs_attainment_iff
    (G : TwoCycleSystem) (t : ℤ) :
    G.HasJointWeightedAndAbsAttainerAt t ↔
      t ∈ G.coherentInterval 0 ∩ G.coherentInterval 1

theorem normalize_eq_iff_pos_scalar
    {S : Type*} [Fintype S]
    (x y : S → ℚ)
    (hx : ∀ s, 0 ≤ x s) (hy : ∀ s, 0 ≤ y s)
    (hX : 0 < ∑ s, x s) (hY : 0 < ∑ s, y s) :
    normalize x = normalize y ↔
      ∃ λ : ℚ, 0 < λ ∧ ∀ s, y s = λ * x s
```

The main proof-engineering recommendation is to prove path residual realization before graph optimization. It supplies explicit witnesses and avoids making existence depend on a general integer-programming development.

---

## 8. Small independent exact Rust oracle

This oracle exhausts all triangular sectors
\[
r\to v\to u\to r
\]
with claims in \(\{-1,0,1\}\) and prices in \(\{0,1,2\}\), then all ordered pairs of those sectors.

It computes costs directly from vertex potentials, independently of the reduction formula. It checks:

- the conditional arc-reduced cost;
- each separate minimum and its entire interval within the test window;
- simultaneous attainment after identification;
- the weighted-median characterization of all joint optima.

The finite search is exact for this family:

- all anchors lie in \([-2,2]\), so \([-4,4]\) contains a global minimizer and every finite interval endpoint;
- for fixed \(t\in[-4,4]\), an optimal \(u\) can be chosen between \(t+c_1\) and \(-c_2\), hence in \([-5,5]\).

```rust
#[derive(Clone, Copy, Debug)]
enum Iv {
    All,
    Empty,
    Seg(i64, i64),
}

impl Iv {
    fn has(self, t: i64) -> bool {
        match self {
            Iv::All => true,
            Iv::Empty => false,
            Iv::Seg(l, h) => l <= t && t <= h,
        }
    }

    fn meet(self, other: Iv) -> Iv {
        match (self, other) {
            (Iv::Empty, _) | (_, Iv::Empty) => Iv::Empty,
            (Iv::All, x) | (x, Iv::All) => x,
            (Iv::Seg(a, b), Iv::Seg(c, d)) => {
                let l = a.max(c);
                let h = b.min(d);
                if l <= h { Iv::Seg(l, h) } else { Iv::Empty }
            }
        }
    }
}

fn predicted_interval(a0: i64, b0: i64, a: i64, b: i64) -> Iv {
    if a > b {
        Iv::Seg(a0, a0)
    } else if b > a {
        Iv::Seg(b0, b0)
    } else if a == 0 {
        Iv::All
    } else {
        Iv::Seg(a0.min(b0), a0.max(b0))
    }
}

struct Case {
    anchors: [i64; 2],
    prices: [i64; 2],
    interval: Iv,
    minimum: i64,
    // Exact direct-potential oracle for t = -4, ..., 4.
    values: Vec<i64>,
}

fn main() {
    let mut cases = Vec::new();

    // Nine claim/price choices per edge, three edges.
    for mut code in 0usize..729 {
        let mut c = [0i64; 3];
        let mut w = [0i64; 3];

        for e in 0..3 {
            let digit = code % 9;
            code /= 9;
            c[e] = (digit % 3) as i64 - 1;
            w[e] = (digit / 3) as i64;
        }

        let a0 = c[0];
        let b0 = -(c[1] + c[2]);
        let a = w[0];
        let b = w[1].min(w[2]);
        let interval = predicted_interval(a0, b0, a, b);

        let values: Vec<i64> = (-4i64..=4)
            .map(|t| {
                (-5i64..=5)
                    .map(|u| {
                        w[0] * (c[0] - t).abs()
                            + w[1] * (c[1] + t - u).abs()
                            + w[2] * (c[2] + u).abs()
                    })
                    .min()
                    .unwrap()
            })
            .collect();

        let minimum = *values.iter().min().unwrap();
        let predicted_min = a.min(b) * (a0 - b0).abs();
        assert_eq!(minimum, predicted_min);

        for (j, &value) in values.iter().enumerate() {
            let t = j as i64 - 4;
            let reduced = a * (t - a0).abs() + b * (t - b0).abs();
            assert_eq!(value, reduced);
            assert_eq!(value == minimum, interval.has(t));
        }

        cases.push(Case {
            anchors: [a0, b0],
            prices: [a, b],
            interval,
            minimum,
            values,
        });
    }

    let mut pairs = 0usize;

    for x in &cases {
        for y in &cases {
            let intersection = x.interval.meet(y.interval);
            let joint_min = (0..9)
                .map(|j| x.values[j] + y.values[j])
                .min()
                .unwrap();

            let nonempty = !matches!(intersection, Iv::Empty);
            assert_eq!(
                joint_min == x.minimum + y.minimum,
                nonempty
            );

            let z = [
                x.anchors[0], x.anchors[1],
                y.anchors[0], y.anchors[1],
            ];
            let p = [
                x.prices[0], x.prices[1],
                y.prices[0], y.prices[1],
            ];
            let total: i64 = p.iter().sum();

            for j in 0..9 {
                let t = j as i64 - 4;
                let separate =
                    x.values[j] == x.minimum &&
                    y.values[j] == y.minimum;
                assert_eq!(separate, intersection.has(t));

                let left: i64 = (0..4)
                    .filter(|&k| z[k] < t)
                    .map(|k| p[k])
                    .sum();
                let right: i64 = (0..4)
                    .filter(|&k| z[k] > t)
                    .map(|k| p[k])
                    .sum();

                let median = total == 0 ||
                    (2 * left <= total && 2 * right <= total);

                assert_eq!(
                    x.values[j] + y.values[j] == joint_min,
                    median
                );
            }

            pairs += 1;
        }
    }

    println!("checked {} sectors and {} ordered pairs",
             cases.len(), pairs);
}
```

This is a regression oracle, not a substitute for the general proofs. It particularly exercises tied prices, zero prices, incompatible intervals, and optimizer nonuniqueness.

## Remaining uncertainty

The interval solution is exact under the stated structural interpretation. The unresolved semantic point is what the brief intends by a “sector abs-circulation profile.”

- If it means literal absolute circulations of retained declared cycles, potential changes and reoptimization cannot alter it.
- If it means attained absolute residual masses or weighted sector costs, compatibility and the positive-total/scalar premises above are necessary distinctions.
- If identification also changes the declared sectors or merges edges, an additional explicit transport rule is needed before a profile-preservation theorem can be stated.