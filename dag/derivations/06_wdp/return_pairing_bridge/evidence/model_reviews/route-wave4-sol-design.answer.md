## 1. Proposed interpretation and scope

I would build this as a chain of small theorems, with explicit interfaces between the layers.

Two terms in the brief need definitions rather than assumptions:

- **Anchor:** specify exactly which entries are translated together. Common shifts can cancel; arbitrary independent shifts generally do not.
- **Squared-coordinate readout:** distinguish
  \[
  N(z)_i=|z_i|^2
  \quad\text{from}\quad
  S(z)_i=z_i^2.
  \]
  Both have a row-sparse descent theorem over \(\mathbb Q(i)\), but their factor maps and behavior under quarter-turns differ. The diagonal nonnegative capacity naturally corresponds to \(N\).

The sector list should remain an **indexed finite list**. Repeated sector labels must not be silently merged. Integer charges are supplied data; any additional restrictions imposed by their realization as circulations must be carried separately.

---

## 2. Minima, diagonal capacity, and matched products

### Hypotheses

Let \(I\) be the supplied finite index type. Work over an ordered field \(K\), for example \(\mathbb Q\) or \(\mathbb R\).

For each \(i\), supply:

- a feasible type \(X_i\);
- a function \(f_i:X_i\to K\);
- a specified minimizer \(x_i^\ast\);
- proofs
  \[
  0\le f_i(x),\qquad f_i(x_i^\ast)\le f_i(x)
  \quad(x\in X_i).
  \]

Write \(\mu_i=f_i(x_i^\ast)\).

For \(q\in\mathbb Z^I\), define
\[
C_\mu(q)=\sum_i\mu_iq_i^2,
\qquad
B_\mu(q,r)=\sum_i\mu_iq_ir_i.
\]

### Lemma 1 — constructive attainment of the diagonal capacity

On the **rectangular feasible space** \(\prod_iX_i\),
\[
C_\mu(q)
=\min_x\sum_i q_i^2 f_i(x_i),
\]
and the supplied tuple \(x^\ast=(x_i^\ast)_i\) attains the minimum.

**Proof:** multiply each sector-minimum inequality by \(q_i^2\ge0\), then sum.

This requires independent sector feasibility. Separate minimizers on a shared, coupled feasible space are insufficient.

**Exact control:** on the common space \(\{0,1\}\), let
\[
f_1(t)=t,\qquad f_2(t)=1-t.
\]
Both separate minima are zero, but \(\min_t(f_1(t)+f_2(t))=1\).

### Lemma 2 — matched products

Given analogous nonnegative data \(g_i:Y_i\to K\), with minima \(\nu_i\), define
\[
h_i(x,y)=f_i(x)g_i(y).
\]
Then
\[
\min_{X_i\times Y_i}h_i=\mu_i\nu_i,
\]
attained by the supplied pair of minimizers.

Thus the matched-product capacity and polarization are
\[
C_{\mu\nu}(q)=\sum_i\mu_i\nu_iq_i^2,\qquad
B_{\mu\nu}(q,r)=\sum_i\mu_i\nu_iq_ir_i.
\]

They are **not**, in general, products of capacities or polarizations.

**Exact control:** for two sectors with \(\mu=\nu=(1,1)\) and \(q=(1,1)\),
\[
C_{\mu\nu}(q)=2,\qquad C_\mu(q)C_\nu(q)=4.
\]

### Lemma 3 — polarization and pullback

\[
2B_\mu(q,r)=C_\mu(q+r)-C_\mu(q)-C_\mu(r).
\]

More generally, if \(T\) is additive and a quadratic form is pulled back along \(T\), then its polarization is pulled back along \(T\) in both arguments.

This is the reusable lemma for correspondence of polarizations. It avoids re-proving correspondence separately at every representation layer.

---

## 3. The active-sector quotient—and its limits

Define
\[
I_+=\{i:\mu_i>0\},
\qquad
K_\mu=\{q:\ q_i=0\text{ for every }i\in I_+\}.
\]

### Theorem 4 — exact active quotient

For nonnegative weights,
\[
C_\mu(q)=0
\iff q\in K_\mu
\iff \forall r,\ B_\mu(q,r)=0.
\]

Restriction to active coordinates is surjective, has kernel \(K_\mu\), and induces
\[
\mathbb Z^I/K_\mu\cong\mathbb Z^{I_+}.
\]
Zero extension gives an explicit inverse on active coordinates.

Both \(C_\mu\) and \(B_\mu\) descend, and the descended quadratic form is positive definite.

For matched products,
\[
I_+(\mu\nu)=I_+(\mu)\cap I_+(\nu).
\]
A matched product can therefore discard additional sectors.

### Scope restrictions

1. This is the quotient by the **radical**, not by equality of capacity values:
   \[
   C_\mu(q)=C_\mu(r)\not\Rightarrow q-r\in K_\mu.
   \]
   With one weight \(1\), \(q=1,r=-1\) is a counterexample.

2. It need not preserve unrecorded sector observables.

3. A linear update descends through this quotient only if it sends invisible inputs to invisible outputs.

4. Squared-coordinate fibers are not an additive quotient. For example, \(1\) and \(-1\) have the same square, but adding \(1\) distinguishes them.

5. Nonnegativity is essential to the zero-capacity characterization. With weights \((1,-1)\), the nonzero vector \((1,1)\) has zero capacity.

---

## 4. Four returns, quarter-turns, and anchors

For an integer four-return record \(v=(a,b,c,d)\), put
\[
T(v)=(a-c)+i(b-d).
\]

Choose the rotation convention
\[
R(a,b,c,d)=(d,a,b,c).
\]
Then
\[
T(Rv)=iT(v),\qquad R^4v=v.
\]

The opposite rotation gives multiplication by \(-i\); that sign must be fixed in the specification.

### Lemma 5 — odd-coordinate quotient

\[
\ker T=\{(u,v,u,v):u,v\in\mathbb Z\}.
\]

The map \(T:\mathbb Z^4\to\mathbb Z[i]\) is surjective. It remains surjective if records may be arbitrary nonnegative integer quadruples: represent \(x+iy\) by
\[
(x^+,y^+,x^-,y^-).
\]

This does **not** establish surjectivity for a constrained collection of actual four-return orbits. That requires a separate realization theorem.

### Correspondence of capacities and polarizations

For sectorwise records, write \(T(v)=x+iy\). Then
\[
\sum_i\mu_i|T(v)_i|^2=C_\mu(x)+C_\mu(y).
\]

Its real polarization is
\[
B_{\mathbb R}(z,w)
=\sum_i\mu_i\operatorname{Re}(\overline{z_i}w_i).
\]
Consequently,
\[
B_{\mathbb R}(T(v),T(w))
=B_\mu(x_v,x_w)+B_\mu(y_v,y_w).
\]

Using the conjugate-linear-first convention
\[
H(z,w)=\sum_i\mu_i\overline{z_i}w_i,
\]
one also recovers
\[
H(z,w)=B_{\mathbb R}(z,w)-iB_{\mathbb R}(z,iw).
\]

Thus the real polarization determines the Hermitian form when quarter-turning an argument is available.

In contrast, the complex-square form \(\sum_i\mu_i z_i^2\) has complex-bilinear polarization and changes sign under \(z\mapsto iz\). It must not be identified with the nonnegative capacity.

### Lemma 6 — anchor invariance is a kernel statement

For any additive feature map \(L\),
\[
L(v-h)=L(v)\iff L(h)=0.
\]

For four returns,
\[
T(v-h)
=T(v)-\bigl((h_a-h_c)+i(h_b-h_d)\bigr).
\]
Hence anchor invariance holds exactly when
\[
h_a=h_c,\qquad h_b=h_d.
\]

A single common anchor is sufficient, but not necessary: separate anchors for the two opposite pairs are also safe.

**Independent-anchor counterexample:** start with \(v=(0,0,0,0)\). Subtracting \(h=(1,0,0,0)\) changes \(T(v)\) from \(0\) to \(-1\), and changes unit-weight capacity from \(0\) to \(1\).

### Circulation version of the same lemma

If a supplied circulation is represented as
\[
q_i(p)=\sum_e c_{ie}p_e,\qquad \sum_e c_{ie}=0,
\]
then a common price shift gives
\[
q_i(p+h\mathbf1)=q_i(p).
\]

For an independent anchor array \(h_e\), the exact condition is
\[
q_i(p+h)=q_i(p)
\iff \sum_e c_{ie}h_e=0.
\]

**Exact counterexample:** \(c=(1,-1)\), \(p=(0,0)\), \(h=(1,0)\) changes the charge from \(0\) to \(1\).

The conservation hypothesis is additional data needed to formalize “price-weighted circulation”; it is not implied merely by supplying integers called charges.

Finally, common translation of points and their basepoint preserves centered forms:
\[
B_{o+t}(x+t,y+t)=B_o(x,y),
\quad B_o(x,y):=B(x-o,y-o).
\]
Changing only the basepoint generally does not. Thus “common-anchor invariance” needs its action stated precisely.

---

## 5. Exact row-sparse descent over Gaussian rationals

Let \(I,J\) be finite indexed types and
\[
A\in\mathbb Q(i)^{J\times I}.
\]

Define
\[
N(z)_i=|z_i|^2.
\]

Say the readout **descends through \(A\)** if
\[
N(x)=N(y)\Longrightarrow N(Ax)=N(Ay)
\quad\text{for all }x,y\in\mathbb Q(i)^I.
\]

Equivalently, the update is well-defined on readout fibers.

### Theorem 7 — norm-square descent criterion

The following are equivalent:

1. \(N\) descends through \(A\).
2. Every row of \(A\) has at most one nonzero entry.
3. The explicit linear map
   \[
   F(s)_j=\sum_i |A_{ji}|^2s_i
   \]
   satisfies
   \[
   N(Az)=F(N(z))
   \quad\text{for every }z.
   \]

No surjectivity of \(N\) onto all nonnegative rational vectors is needed. The explicit \(F\) is defined on all of \(\mathbb Q^I\); only its restriction to the actual readout image is forced by descent.

### Constructive necessity

Suppose row \(j\) has nonzero entries
\[
a=A_{jk},\qquad b=A_{j\ell},\qquad k\ne\ell.
\]
Put \(\gamma=a\overline b\ne0\).

Choose
\[
t=\begin{cases}
1,&\operatorname{Re}\gamma\ne0,\\
i,&\operatorname{Re}\gamma=0.
\end{cases}
\]
In the second case \(\operatorname{Im}\gamma\ne0\).

Set
\[
x=e_k+t e_\ell,\qquad y=e_k-t e_\ell.
\]
Then \(N(x)=N(y)\), while at row \(j\),
\[
|(Ax)_j|^2-|(Ay)_j|^2
=
\begin{cases}
4\operatorname{Re}\gamma,&t=1,\\
4\operatorname{Im}\gamma,&t=i,
\end{cases}
\]
which is nonzero.

This gives a finite exact decision procedure and an explicit counterexample when the criterion fails.

### Literal-square variant

For
\[
S(z)_i=z_i^2,
\]
the same row-sparse equivalence holds, but the factor map is
\[
F_S(s)_j=\sum_i A_{ji}^2s_i.
\]
Necessity uses \(e_k+e_\ell\) and \(e_k-e_\ell\), whose output-square difference is \(4ab\ne0\).

### Essential domain restrictions

The norm-square theorem needs independent complex probes—or a domain containing their suitable scaled copies.

It is false as stated for real-only inputs:

- row \(A=[1,i]\) is not row-sparse;
- nevertheless, for real inputs,
  \[
  |x+iy|^2=x^2+y^2.
  \]

It is also false as a necessity statement on arbitrary constrained input sets. On the subspace \(z_1=z_2\), the dense row \([1,1]\) has output norm square \(4|z_1|^2\), determined by the readout.

---

## 6. Constructive denominator and nonzero scaling

Write each rational component of each matrix entry with positive denominator. Define
\[
D=
\prod_{j,i}
\operatorname{den}(\operatorname{Re}A_{ji})\,
\operatorname{den}(\operatorname{Im}A_{ji}).
\]

The empty product is \(1\).

### Lemma 8 — denominator clearing

Constructively:

1. \(D>0\), hence \(D\ne0\).
2. Every component denominator divides \(D\).
3. \(B=DA\) has Gaussian-integer entries.
4. \(B_{ji}=0\iff A_{ji}=0\).
5. For every Gaussian-integer vector \(u\),
   \[
   A(Du)=Bu\in\mathbb Z[i]^J.
   \]

Thus the admissible lattice
\[
\Lambda_A=\{z\in\mathbb Z[i]^I:Az\in\mathbb Z[i]^J\}
\]
contains \(D\mathbb Z[i]^I\).

### Lemma 9 — scaling preserves a witness

For a positive integer \(D\),
\[
N(Dx)=D^2N(x),\qquad N(A(Dx))=D^2N(Ax).
\]

If an output-coordinate difference is \(\delta\ne0\), its scaled difference is
\[
D^2\delta\ne0.
\]
The last step must explicitly use \(D\ne0\) and the absence of zero divisors—not just an informal cancellation.

Therefore the row-sparse criterion remains necessary and sufficient when testing only \(z\in\Lambda_A\): the constructive witnesses \(Dx,Dy\) have integral inputs and integral updated outputs.

### Active weighted version

For input weights \(\mu_i\ge0\), output weights \(\nu_j\ge0\), and coordinate readouts
\[
N_\mu(z)_i=\mu_i|z_i|^2,
\]
descent holds exactly when every active output row \(j\), with \(\nu_j>0\),

- vanishes on every inactive input column;
- has at most one nonzero entry among active input columns.

Rows with \(\nu_j=0\) impose no condition.

An explicit factor map is
\[
F(s)_j
=\sum_{\mu_i>0}
\frac{\nu_j|A_{ji}|^2}{\mu_i}s_i.
\]

### Coordinate readout is stronger than total capacity

If only the total \(\sum_j|(Az)_j|^2\) must depend on coordinate norms, the criterion is instead that \(A^\ast A\) be diagonal.

For example,
\[
A=\begin{pmatrix}1&1\\1&-1\end{pmatrix}
\]
has dense rows but satisfies
\[
\|Az\|^2=2\|z\|^2.
\]
Its individual output-coordinate norms do not descend.

---

## 7. Lean-shaped interfaces

These are proposed interfaces, not a claim of compiled Lean. `GQ`, `GZ`, their embeddings, conjugation, and `normSq` should be implemented once as exact algebraic types.

```lean
-- Rational specialization of the ordered-field minimum layer.
structure SectorMin (I : Type*) (X : I → Type*) where
  value  : (i : I) → X i → ℚ
  argmin : (i : I) → X i
  nonneg : ∀ i x, 0 ≤ value i x
  least  : ∀ i x, value i (argmin i) ≤ value i x

def capacity [Fintype I] (μ : I → ℚ) (q : I → ℤ) : ℚ :=
  ∑ i, μ i * (q i : ℚ)^2

def polar [Fintype I] (μ : I → ℚ)
    (q r : I → ℤ) : ℚ :=
  ∑ i, μ i * (q i : ℚ) * (r i : ℚ)

theorem attained_diagonal
    [Fintype I] (M : SectorMin I X) (q : I → ℤ) :
    (∀ x : (i : I) → X i,
      capacity (fun i => M.value i (M.argmin i)) q
        ≤ ∑ i, (q i : ℚ)^2 * M.value i (x i)) ∧
    capacity (fun i => M.value i (M.argmin i)) q
      = ∑ i, (q i : ℚ)^2 * M.value i (M.argmin i)

theorem polarization_identity [Fintype I] (μ) (q r) :
  2 * polar μ q r =
    capacity μ (q + r) - capacity μ q - capacity μ r

theorem capacity_zero_iff [Fintype I]
    (hμ : ∀ i, 0 ≤ μ i) :
  capacity μ q = 0 ↔ ∀ i, 0 < μ i → q i = 0

theorem radical_iff_active_zero [Fintype I]
    (hμ : ∀ i, 0 ≤ μ i) :
  (∀ r, polar μ q r = 0) ↔ ∀ i, 0 < μ i → q i = 0

def odd (v : Fin 4 → ℤ) : GZ := ...
def rotate (v : Fin 4 → ℤ) : Fin 4 → ℤ := ...

theorem odd_rotate (v) :
  odd (rotate v) = gaussianI * odd v

theorem odd_kernel (v) :
  odd v = 0 ↔ v 0 = v 2 ∧ v 1 = v 3

theorem odd_surjective : Function.Surjective odd
```

The descent layer should expose both a Boolean test and a witness-producing procedure.

```lean
def RowSparse (A : J → I → GQ) : Prop :=
  ∀ j i k, A j i ≠ 0 → A j k ≠ 0 → i = k

def normRead (z : I → GQ) : I → ℚ :=
  fun i => normSq (z i)

def FiberDesc
    (rin : X → U) (rout : Y → V) (f : X → Y) : Prop :=
  ∀ x y, rin x = rin y → rout (f x) = rout (f y)

theorem norm_desc_iff_rowSparse
    [Fintype I] [Fintype J] :
  FiberDesc normRead normRead (matVec A) ↔ RowSparse A

theorem norm_factor_of_rowSparse
    [Fintype I] [Fintype J] (hA : RowSparse A) :
  ∀ z j,
    normSq (matVec A z j)
      = ∑ i, normSq (A j i) * normSq (z i)

def commonDen [Fintype I] [Fintype J]
    (A : J → I → GQ) : ℕ := ...

theorem commonDen_pos :
  0 < commonDen A

theorem commonDen_integral :
  ∀ j i, IsGaussianInteger (ofNat (commonDen A) * A j i)

theorem nonSparse_integral_witness
    [Fintype I] [Fintype J] (hA : ¬ RowSparse A) :
  ∃ x y : I → GZ,
    normRead (embedVec x) = normRead (embedVec y) ∧
    IntegralVec (matVec A (embedVec x)) ∧
    IntegralVec (matVec A (embedVec y)) ∧
    normRead (matVec A (embedVec x))
      ≠ normRead (matVec A (embedVec y))
```

Important reusable proof obligations are:

- product-of-denominators divisibility, including empty dimensions;
- positivity of `commonDen`;
- nonzero preservation under scalar multiplication;
- the two-probe cross-term identity;
- zero extension/restriction for active coordinates;
- pullback of polarization.

---

## 8. Small independent exact Rust oracle

The oracle below uses no floating point and no external crates. It tests readout fibers directly on a finite box, independently of the row-sparse test.

A matrix is represented as \(A=B/D\), with \(B\) Gaussian integral. For fixed \(A\), comparing output squared norms is equivalent to comparing the integer numerators \(|Bx|^2\).

Arithmetic is checked: overflow causes failure rather than silent loss of exactness.

```rust
use std::collections::BTreeMap;

fn add(a: i128, b: i128) -> i128 { a.checked_add(b).unwrap() }
fn sub(a: i128, b: i128) -> i128 { a.checked_sub(b).unwrap() }
fn mul(a: i128, b: i128) -> i128 { a.checked_mul(b).unwrap() }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Z(i128, i128); // Gaussian integer

impl Z {
    fn plus(self, b: Z) -> Z {
        Z(add(self.0, b.0), add(self.1, b.1))
    }
    fn times(self, b: Z) -> Z {
        Z(
            sub(mul(self.0, b.0), mul(self.1, b.1)),
            add(mul(self.0, b.1), mul(self.1, b.0)),
        )
    }
    fn norm(self) -> i128 {
        add(mul(self.0, self.0), mul(self.1, self.1))
    }
}

#[derive(Clone, Copy)]
struct Q { n: i128, d: i128 }

#[derive(Clone, Copy)]
struct Cq { re: Q, im: Q }

fn q(n: i128, d: i128) -> Q {
    assert!(d > 0);
    Q { n, d }
}

fn clear_den(a: &[Vec<Cq>]) -> (i128, Vec<Vec<Z>>) {
    let n = a.first().map_or(0, |r| r.len());
    assert!(a.iter().all(|r| r.len() == n));

    let mut d = 1;
    for row in a {
        for c in row {
            assert!(c.re.d > 0 && c.im.d > 0);
            d = mul(d, c.re.d);
            d = mul(d, c.im.d);
        }
    }
    assert!(d > 0);

    let b = a.iter().map(|row| {
        row.iter().map(|c| {
            assert_eq!(d % c.re.d, 0);
            assert_eq!(d % c.im.d, 0);
            Z(mul(c.re.n, d / c.re.d),
              mul(c.im.n, d / c.im.d))
        }).collect()
    }).collect();

    (d, b)
}

fn mv(a: &[Vec<Z>], x: &[Z]) -> Vec<Z> {
    a.iter().map(|row| {
        assert_eq!(row.len(), x.len());
        row.iter().zip(x).fold(Z(0, 0), |s, (c, v)| {
            s.plus(c.times(*v))
        })
    }).collect()
}

fn read(x: &[Z]) -> Vec<i128> {
    x.iter().map(|z| z.norm()).collect()
}

fn out_read(a: &[Vec<Z>], x: &[Z]) -> Vec<i128> {
    read(&mv(a, x))
}

fn row_sparse(a: &[Vec<Z>]) -> bool {
    a.iter().all(|r| r.iter().filter(|&&z| z != Z(0, 0)).count() <= 1)
}

fn grid() -> Vec<Z> {
    let mut g = Vec::new();
    for re in -1..=1 {
        for im in -1..=1 {
            g.push(Z(re, im));
        }
    }
    g
}

// Independent finite fiber test, not a cross-term implementation.
fn descends_on_box(a: &[Vec<Z>]) -> bool {
    assert!(a.iter().all(|r| r.len() == 2));
    let g = grid();
    let mut seen: BTreeMap<Vec<i128>, Vec<i128>> = BTreeMap::new();

    for &u in &g {
        for &v in &g {
            let x = [u, v];
            let key = read(&x);
            let value = out_read(a, &x);
            if let Some(old) = seen.get(&key) {
                if old != &value { return false; }
            } else {
                seen.insert(key, value);
            }
        }
    }
    true
}

fn main() {
    // All 625 two-by-two matrices over {0, 1, -1, i, -i}.
    let entries = [Z(0,0), Z(1,0), Z(-1,0), Z(0,1), Z(0,-1)];
    for code in 0usize..625 {
        let mut t = code;
        let mut a = vec![vec![Z(0,0); 2]; 2];
        for row in &mut a {
            for z in row {
                *z = entries[t % 5];
                t /= 5;
            }
        }
        assert_eq!(row_sparse(&a), descends_on_box(&a));
    }

    // Rational row [1/2, i/3]; D = 6, B = [3, 2i].
    let a = vec![vec![
        Cq { re: q(1,2), im: q(0,1) },
        Cq { re: q(0,1), im: q(1,3) },
    ]];
    let (d, b) = clear_den(&a);
    assert_eq!(d, 6);
    assert_eq!(b, vec![vec![Z(3,0), Z(0,2)]]);
    let x = [Z(1,0), Z(0,1)];
    let y = [Z(1,0), Z(0,-1)];
    assert_eq!(read(&x), read(&y));
    assert_eq!(out_read(&b, &x), vec![1]);
    assert_eq!(out_read(&b, &y), vec![25]);
    // These are also the actual readouts of A(Dx), A(Dy).

    // Dense rows can preserve total capacity while failing coordinate descent.
    let h = vec![
        vec![Z(1,0), Z(1,0)],
        vec![Z(1,0), Z(-1,0)],
    ];
    assert!(!descends_on_box(&h));
    let g = grid();
    for &u in &g {
        for &v in &g {
            let x = [u, v];
            let total = out_read(&h, &x).into_iter().fold(0, add);
            assert_eq!(total, mul(2, add(u.norm(), v.norm())));
        }
    }

    // Four-return quarter-turn control.
    let odd = |v: [i128; 4]| Z(sub(v[0], v[2]), sub(v[1], v[3]));
    let v = [1, 2, 3, 4];
    let rv = [v[3], v[0], v[1], v[2]];
    assert_eq!(odd(rv), Z(0,1).times(odd(v)));

    // Common versus independent return anchors.
    assert_eq!(odd([5,5,5,5]), Z(0,0));
    assert_eq!(odd([1,0,0,0]).norm(), 1);

    // Nonnegative matched minima.
    let mut best = i128::MAX;
    for u in [3_i128, 1] {
        for v in [2_i128, 4] {
            best = best.min(mul(u, v));
        }
    }
    assert_eq!(best, 2);

    println!("625 matrix controls and exact auxiliary controls passed");
}
```

Compile and run with:

```text
rustc --edition=2021 -O oracle.rs
./oracle
```

I have not executed this code here. Its finite controls do not replace the general proofs. They specifically exercise phase-sensitive witnesses, rational denominator clearing, dense total-capacity preservation, quarter-turn convention, and anchor cancellation.

---

## 9. What remains uncertain

The brief does not specify:

- the feasible sector spaces or whether they are independently selectable;
- the precise circulation formula and conservation law;
- the anchor action;
- whether squared-coordinate means \(z_i^2\) or \(|z_i|^2\);
- whether actual four-return records realize independent Gaussian-integer coordinates.

The proposed chain therefore makes these boundaries explicit. In particular, I would **not** claim unrestricted row-sparse necessity for an unspecified constrained circulation family. It becomes checkable once that family is proved to contain the scaled two-coordinate probes above.