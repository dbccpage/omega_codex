## Scope and uncertainty

The brief does not define a repair cost, the feasible repairs, or the operation used to combine costs. Thus it does not determine a unique repair-composition theorem.

I propose the following precise interpretation:

- repair costs are nonnegative;
- composition adds weighted costs;
- all components use one shared feasible state, including one shared root;
- their individual minima are attained together;
- the resulting masses are the weighted minimum values themselves.

Under those declarations, the composition below is exact. A different cost-combination rule or a different conversion from costs to masses would require a different statement.

Everything below uses explicit finite sums, field arithmetic, order, and supplied witnesses. No dynamics premise is needed for the construction.

# 1. Scalar and coordinate declarations

Let \(K\) be an ordered field. Define a **pair** to be two elements of \(K\), with operations
\[
(a,b)+(c,d)=(a+c,b+d),
\]
\[
(a,b)(c,d)=(ac-bd,\ ad+bc),
\]
\[
\overline{(a,b)}=(a,-b).
\]

Its squared readout is
\[
S(a,b)=a^2+b^2.
\]

Direct expansion proves the reusable identities
\[
S(\bar z)=S(z),\qquad S(zw)=S(z)S(w).
\]

For a finite index set \(I\), define
\[
Q(z)=\sum_{i\in I}S(z_i).
\]
The squared distance readout is \(Q(z-w)\). Here, an **isometry** means a map preserving this readout.

These are pairs over \(K\); no element whose square is \(-1\) is required in \(K\).

## Theorem A — supplied-root construction

Suppose:

1. \(I\) is finite;
2. \(m_i\in K\), with \(m_i\geq0\);
3. \(M=\sum_i m_i>0\);
4. supplied \(r_i\in K\) satisfy
   \[
   r_i^2=m_i/M;
   \]
5. supplied phase pairs \(u_i=(a_i,b_i)\) satisfy
   \[
   a_i^2+b_i^2=1.
   \]

Set
\[
z_i=r_i u_i=(r_i a_i,r_i b_i).
\]

Then
\[
S(z_i)=m_i/M,\qquad Q(z)=1.
\]

**Proof.**
\[
S(z_i)=r_i^2(a_i^2+b_i^2)=m_i/M.
\]
Summing gives \(Q(z)=M/M=1\).

The signs of the supplied roots do not affect the readouts. Nonnegative roots are convenient, not necessary.

### Separate raw roots also suffice

Instead of normalized roots, one may supply
\[
s_i^2=m_i,\qquad t^2=M,\qquad t\ne0,
\]
and use \(r_i=s_i/t\).

Conversely, normalized roots do not require a separately supplied root of \(M\).

### Exact phase-independence statement

For any two phase families \(u_i,v_i\) of squared readout one,
\[
S(r_i u_i)=S(r_i v_i).
\]

No probabilistic independence, distinctness, or independent choice procedure is required. The phases may be equal, correlated, or functions of other supplied data.

On a zero-mass index, even the phase condition is unnecessary.

# 2. Rational refinement and its limitation

An ordered field need not contain all the roots needed by Theorem A. The following construction avoids roots for rational masses by increasing the number of coordinates.

## Theorem B — uniform rational refinement

Let \(m_i\) be nonnegative integers and
\[
N=\sum_i m_i>0.
\]

For outcome \(i\), create exactly \(m_iN\) scalar coordinates, each equal to \(1/N\). Use the sum of their squares as that outcome’s readout.

Then
\[
\sum_{k=1}^{m_iN}(1/N)^2
=\frac{m_iN}{N^2}
=\frac{m_i}{N}.
\]

There are exactly
\[
\sum_i m_iN=N^2
\]
coordinates, and their total squared readout is one.

This construction works over \(\mathbb Q\). It also covers any finite rational mass list: multiply the original masses by a common positive denominator, producing integer weights, and normalize those weights.

It is a refinement, not a compression into one pair.

## Lemma C — one rational pair cannot have squared readout \(1/3\)

There are no \(x,y\in\mathbb Q\) satisfying
\[
x^2+y^2=\frac13.
\]

**Proof.** Write \(x=a/c,\ y=b/c\), where \(a,b,c\) are integers, \(c>0\), with no common divisor greater than one. Then
\[
3(a^2+b^2)=c^2.
\]

Reduction modulo \(3\) shows that \(3\mid c\). Write \(c=3d\). Then
\[
a^2+b^2=3d^2.
\]
The only square residues modulo \(3\) are \(0,1\), so \(3\mid a\) and \(3\mid b\), contradicting the chosen common divisor condition.

Thus the rational refinement genuinely changes what can be represented under the declared block readout.

# 3. Finite conjugate pairing and permutation isometries

## Conjugate duplication

Use the finite coordinate set
\[
W=I\times\{+,-\},
\]
with the declared pairing
\[
J(i,+)=(i,-),\qquad J(i,-)=(i,+).
\]

Encode \(z\) by
\[
E(z)_{i,+}=z_i,\qquad E(z)_{i,-}=\bar z_i.
\]

Declare the readout
\[
Q_{\mathrm{pair}}(f)
=\frac12\sum_{w\in W}S(f_w).
\]

Then
\[
Q_{\mathrm{pair}}(E(z))=Q(z),
\]
and, more strongly,
\[
Q_{\mathrm{pair}}(E(z)-E(v))=Q(z-v).
\]

The factor \(1/2\) is essential. With the unweighted sum, duplication doubles the readout.

This gives conjugate pairing over \(\mathbb Q\) without introducing a root of \(2\).

## Permutations

For a bijection \(\pi:W\to W\), set
\[
(P_\pi f)_w=f_{\pi^{-1}(w)}.
\]

Every such permutation preserves the uniform total readout.

To preserve the conjugate-pair condition
\[
f_{Jw}=\bar f_w,
\]
require
\[
\pi J=J\pi.
\]

A permutation satisfying this condition may exchange pairs and may swap the two members of a pair.

For a more general readout
\[
Q_\alpha(f)=\sum_w\alpha_wS(f_w),
\]
the condition
\[
\alpha_{\pi(w)}=\alpha_w
\]
is sufficient for permutation invariance.

### Scalar declarations matter

- On unrestricted pair-valued coordinate families, permutations respect multiplication by arbitrary pairs.
- The conjugate-paired families are closed under multiplication by scalars from \(K\).
- They are not generally closed under multiplying every coordinate by the same arbitrary pair.

Accordingly, the conjugate-paired construction is declared \(K\)-linear, not linear under unrestricted pair multiplication.

Local phase changes also preserve the paired construction: multiply the \(+\) coordinate by a norm-one pair \(u\), and the \(-\) coordinate by \(\bar u\).

### Total versus outcome readouts

An arbitrary coordinate permutation preserves the uniform total readout. It need not preserve each outcome’s block readout.

To preserve all outcome masses, require preservation of the blocks. To relabel outcomes, require that whole blocks are mapped according to the declared relabeling.

# 4. Jointly attained weighted repair minima

## Explicit shared-root model

A feasible state consists of:

- one root \(r\);
- one admissible repair \(d_i\) for each component \(i\);
- satisfaction of all declared feasibility conditions.

Write \(s\) for the whole feasible state. Let
\[
c_i(s)\geq0
\]
be component \(i\)'s repair cost.

Supply numbers \(\mu_i\geq0\) and certificates
\[
\mu_i\leq c_i(s)\quad\text{for every feasible }s,
\]
together with one feasible state \(s_*\) satisfying
\[
c_i(s_*)=\mu_i\quad\text{for every }i.
\]

The latter is **joint attainment**. Merely giving every component the same root domain does not establish it.

If repairs have no coupling beyond the shared root, individual minimizing repairs at one common root provide the required state. With additional coupling, their combined feasibility must also be certified.

## Theorem D — exact weighted minimum composition

Let \(w_i\geq0\), and define
\[
C(s)=\sum_i w_i c_i(s),\qquad
M=\sum_i w_i\mu_i.
\]

For every feasible state,
\[
\boxed{C(s)-M=\sum_i w_i\bigl(c_i(s)-\mu_i\bigr)\geq0.}
\]

At \(s_*\), every summand is zero. Therefore
\[
\boxed{\min_s C(s)=\sum_i w_i\mu_i=M.}
\]

This is a constructive minimum certificate: it consists of a lower bound valid at every feasible state and an explicit attaining state.

### Normalized coordinate composition

If \(M>0\), set
\[
m_i=w_i\mu_i.
\]
The exact normalized masses are
\[
\boxed{p_i=\frac{w_i\mu_i}{\sum_j w_j\mu_j}.}
\]

Supply roots and phases for Theorem A, or use Theorem B when these masses are rational.

If \(M=0\), the minimum-composition identity still holds, but this normalization is undefined.

### How much joint attainment is necessary?

Zero-weight components need not attain their minima at the shared witness.

If the combined minimum is attained, equality
\[
\min C=\sum_iw_i\mu_i
\]
forces every positive-weight component to attain its own minimum at that combined minimizer: a finite sum of nonnegative terms can be zero only when each term is zero.

Without joint attainment, equality can fail. For two roots, take the cost rows
\[
c_1=(1,2),\qquad c_2=(2,1),
\]
with both weights one. The individual minima sum to \(2\), but the combined minimum is \(3\).

## Theorem E — grouping and flattening

Suppose a finer shared-root family has nonnegative minima \(\nu_{ij}\), jointly attained across all declared indices. Let
\[
\mu_i=\sum_j\nu_{ij},\qquad
M=\sum_iw_i\mu_i>0.
\]

Then the direct fine masses are
\[
q_{ij}=\frac{w_i\nu_{ij}}M.
\]

For every block with \(\mu_i>0\), define
\[
p_i=\frac{w_i\mu_i}M,\qquad
t_{ij}=\frac{\nu_{ij}}{\mu_i}.
\]
Then
\[
\boxed{q_{ij}=p_i\,t_{ij}.}
\]

If pair coordinates satisfy
\[
S(A_i)=p_i,\qquad S(B_{ij})=t_{ij},
\]
their products satisfy
\[
S(A_iB_{ij})=q_{ij}.
\]

Thus grouped construction and direct normalization agree exactly.

When \(\mu_i=0\), nonnegativity implies every \(\nu_{ij}=0\). Set the resulting fine coordinates to zero; do not divide by \(\mu_i\).

# 5. Premises genuinely used

| Premise | What it supplies |
|---|---|
| Field division | Normalization by a nonzero total. |
| Order | Nonnegative masses, positive totals, and lower-bound arguments. |
| Finiteness | Explicit sums, finite coordinate constructions, and finite exhaustive checks when feasible states are enumerated. |
| Supplied normalized roots | The particular root-times-phase construction. General root closure is unnecessary. |
| Norm-one phases | Phase-independent squared readouts on nonzero-mass indices. |
| Nonnegative repair weights | Preservation of lower bounds under weighted addition. |
| Joint attainment | Equality between the combined minimum and the weighted sum of individual minima. |
| Positive composed total | Normalization of composed masses. |
| Declared block readout | The meaning of masses after rational refinement or conjugate duplication. |

Further qualifications:

- An ordered field is a sufficient uniform setting, not a claim of the weakest possible algebraic assumptions for every identity.
- A mass can sometimes be represented by a pair even when its square root is absent from the field. Thus supplied square roots are sufficient, not necessary for every pair representation.
- Rational refinement requires no irrational roots.
- A constructive certificate is not automatically an algorithm for finding its witnesses. For an executable finite search, supply an enumeration and exact comparison procedure.
- No time parameter, evolution rule, reversibility assumption, or dynamics law is needed.

If dynamics is added, total preservation must be proved separately. Preservation of total readout does not imply preservation of each mass, nor phase-independent future masses.

For example, the rational map
\[
T(x,y)=\left(\frac{3x-4y}{5},\frac{4x+3y}{5}\right)
\]
preserves \(x^2+y^2\). The inputs
\[
(3/5,4/5),\qquad (3/5,-4/5)
\]
have identical coordinate squares, but their first output squares are respectively
\[
49/625,\qquad 1.
\]

# 6. Lean-shaped interfaces

These are proposed interfaces, not a claim of a compiling file. All displayed lemmas are intended to be proved by finite-sum manipulation, expansion, order, and the supplied certificates.

```lean
structure Pair (K : Type*) where
  re : K
  im : K

def sq [Field K] (z : Pair K) : K :=
  z.re ^ 2 + z.im ^ 2

def conj [Field K] (z : Pair K) : Pair K :=
  ⟨z.re, -z.im⟩

def pmul [Field K] (z w : Pair K) : Pair K :=
  ⟨z.re*w.re - z.im*w.im,
   z.re*w.im + z.im*w.re⟩

def total [Field K] [Fintype I] (z : I → Pair K) : K :=
  ∑ i, sq (z i)

theorem sq_conj [Field K] (z : Pair K) :
  sq (conj z) = sq z

theorem sq_mul [Field K] (z w : Pair K) :
  sq (pmul z w) = sq z * sq w
```

```lean
theorem root_phase_readout
    [LinearOrderedField K] [Fintype I]
    (m r a b : I → K)
    (hm : ∀ i, 0 ≤ m i)
    (hM : 0 < ∑ i, m i)
    (hr : ∀ i, r i ^ 2 = m i / (∑ j, m j))
    (hp : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    let z : I → Pair K :=
      fun i => ⟨r i * a i, r i * b i⟩
    (∀ i, sq (z i) = m i / (∑ j, m j)) ∧
    total z = 1

def Slots (m : I → Nat) (N : Nat) :=
  Σ i, Fin (m i * N)

theorem rational_block_readout
    [Fintype I]
    (m : I → Nat) (N : Nat)
    (hN : N = ∑ i, m i) (hpos : 0 < N) (i : I) :
    (∑ _k : Fin (m i * N), (1 / (N : ℚ)) ^ 2)
      = (m i : ℚ) / (N : ℚ)

theorem no_rational_pair_third :
  ¬ ∃ a b : ℚ, a ^ 2 + b ^ 2 = (1 / 3 : ℚ)
```

For repair composition, let `S` be exactly the type of feasible shared-root states:

```lean
theorem weighted_joint_minimum
    [LinearOrderedField K] [Fintype I]
    (c : I → S → K) (μ w : I → K) (s0 : S)
    (hw : ∀ i, 0 ≤ w i)
    (lower : ∀ i s, μ i ≤ c i s)
    (attain : ∀ i, c i s0 = μ i) :
    (∑ i, w i * c i s0) = (∑ i, w i * μ i) ∧
    ∀ s, (∑ i, w i * μ i) ≤ (∑ i, w i * c i s)

theorem flatten_readout
    [Field K]
    (w μ ν M : K) (hμ : μ ≠ 0) (hM : M ≠ 0) :
    (w * μ / M) * (ν / μ) = w * ν / M
```

Conjugate duplication and permutation proofs should expose their readouts explicitly, rather than hide the factor \(1/2\) or block labels in notation.

# 7. Small independent exact Rust oracle

This oracle uses only integer and rational arithmetic. It checks representative identities, the refinement counts, repair composition and its failure without joint attainment, flattening, and the finite residue fact used in the rational obstruction.

It is not a replacement for the general proofs.

```rust
use std::ops::{Add, Mul, Neg};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q { n: i128, d: i128 }

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
fn q(n: i128, d: i128) -> Q {
    assert!(d > 0);
    let g = gcd(n.checked_abs().unwrap(), d);
    Q { n: n / g, d: d / g }
}
fn cm(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("integer overflow")
}
impl Add for Q {
    type Output = Q;
    fn add(self, b: Q) -> Q {
        q(cm(self.n, b.d).checked_add(cm(b.n, self.d)).unwrap(),
          cm(self.d, b.d))
    }
}
impl Mul for Q {
    type Output = Q;
    fn mul(self, b: Q) -> Q {
        q(cm(self.n, b.n), cm(self.d, b.d))
    }
}
impl Neg for Q {
    type Output = Q;
    fn neg(self) -> Q {
        q(self.n.checked_neg().unwrap(), self.d)
    }
}

type P = (Q, Q);
fn sq(z: P) -> Q { z.0*z.0 + z.1*z.1 }
fn bar(z: P) -> P { (z.0, -z.1) }
fn pmul(z: P, w: P) -> P {
    (z.0*w.0 + -(z.1*w.1), z.0*w.1 + z.1*w.0)
}
fn sum(xs: impl IntoIterator<Item = Q>) -> Q {
    xs.into_iter().fold(q(0, 1), |a, b| a + b)
}

fn refinement(m: &[usize]) {
    let n: usize = m.iter().sum();
    assert!(n > 0);
    let a = q(1, n as i128);
    let blocks: Vec<Q> = m.iter().map(|&mi| {
        sum((0..mi*n).map(|_| a*a))
    }).collect();
    for (&mi, &v) in m.iter().zip(&blocks) {
        assert_eq!(v, q(mi as i128, n as i128));
    }
    assert_eq!(sum(blocks), q(1, 1));
    assert_eq!(m.iter().map(|&mi| mi*n).sum::<usize>(), n*n);
}

fn main() {
    // Supplied roots and independently supplied norm-one phases.
    let roots = [q(3, 5), q(4, 5)];
    let phases = [(q(3, 5), q(4, 5)), (q(0, 1), q(1, 1))];
    let z: Vec<P> = roots.iter().zip(phases).map(|(&r, u)| {
        assert_eq!(sq(u), q(1, 1));
        (r*u.0, r*u.1)
    }).collect();
    assert_eq!(sq(z[0]), q(9, 25));
    assert_eq!(sq(z[1]), q(16, 25));
    assert_eq!(sum(z.iter().copied().map(sq)), q(1, 1));
    assert_eq!(sq(pmul(phases[0], phases[1])),
               sq(phases[0]) * sq(phases[1]));

    // Conjugate duplication, with the declared half-weight readout.
    let paired = [z[0], bar(z[0]), z[1], bar(z[1])];
    let paired_readout = |v: &[P]| {
        q(1, 2) * sum(v.iter().copied().map(sq))
    };
    assert_eq!(paired_readout(&paired), q(1, 1));

    // This permutation commutes with j -> j xor 1.
    let pi = [3usize, 2, 1, 0];
    for j in 0..4 {
        assert_eq!(pi[j ^ 1], pi[j] ^ 1);
    }
    let moved: Vec<P> = pi.iter().map(|&j| paired[j]).collect();
    assert_eq!(paired_readout(&moved), paired_readout(&paired));
    for j in 0..4 {
        assert_eq!(moved[j ^ 1], bar(moved[j]));
    }

    refinement(&[1, 2, 0]); // Includes squared block mass 1/3.
    refinement(&[2, 6]);

    // Two cost rows on three shared roots; root zero attains both minima.
    let costs = [[1i128, 4, 1], [2, 2, 5]];
    let weights = [2i128, 3];
    let mu = costs.map(|row| *row.iter().min().unwrap());
    let lower = (0..2).map(|i| weights[i]*mu[i]).sum::<i128>();
    let combined: Vec<i128> = (0..3).map(|r| {
        (0..2).map(|i| weights[i]*costs[i][r]).sum()
    }).collect();
    assert_eq!(mu, [1, 2]);
    assert_eq!(lower, 8);
    assert_eq!(*combined.iter().min().unwrap(), lower);
    assert_eq!([q(2, 8), q(6, 8)], [q(1, 4), q(3, 4)]);

    // Same root domain, but no jointly attaining root.
    let bad = [[1i128, 2], [2, 1]];
    let separate: i128 = bad.iter().map(|r| *r.iter().min().unwrap()).sum();
    let together = (0..2).map(|r| bad[0][r] + bad[1][r]).min().unwrap();
    assert_eq!((separate, together), (2, 3));

    // Exact grouped-versus-flat normalization, including a zero leaf.
    let leaves = [[1i128, 0], [1, 1]];
    for i in 0..2 {
        let block: i128 = leaves[i].iter().sum();
        for &v in &leaves[i] {
            assert_eq!(
                q(weights[i]*block, 8) * q(v, block),
                q(weights[i]*v, 8)
            );
        }
    }

    // Finite residue certificate supporting the rational obstruction:
    // 3(a²+b²)=c² modulo 9 forces a,b,c all divisible by 3.
    for a in 0i128..9 {
        for b in 0i128..9 {
            for c in 0i128..9 {
                if (3*(a*a + b*b) - c*c).rem_euclid(9) == 0 {
                    assert!(a % 3 == 0 && b % 3 == 0 && c % 3 == 0);
                }
            }
        }
    }

    println!("all exact checks passed");
}
```

**Remaining uncertainty:** only the intended meaning of “weighted repair” and its mass-conversion rule is unresolved by the brief. With additive costs, joint attainment, and identity conversion to masses, the boxed formulas give the exact composition.