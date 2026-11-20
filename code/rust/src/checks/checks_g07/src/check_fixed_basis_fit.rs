//! Exact, data-free fixture for the fixed-basis fit of DER-363.
//!
//! Source: the proposal "presentation-indexed hardness, one worked case" (2026-11-13),
//! written up in atlas/computation_complexity_pvnp/fixed_basis_fit_worked_example.md.
//! The model is, for one block with unit vectors u_b in Q^n and weights w of shape B x C,
//!
//!   sum_c X_c (x) X_c,   X_c = sum_b w[b][c] u_b u_b^T.
//!
//! With G = w w^T and P_b = u_b u_b^T this is sum_{b,b'} G[b][b'] P_b (x) P_b'.
//!
//! Everything here is rational arithmetic on two small synthetic instances (n = 4 and
//! n = 2). The unit vectors are columns of products of rational Givens rotations, so they
//! have norm exactly 1; the weights are small integers from a fixed generator. No
//! competition data, no floating point, no solver. Each check prints one line; the exit
//! code is 1 if any check fails.
//!
//! What the checks are: instances of the algebra, at these sizes. What they are not: a
//! proof for all sizes, a hardness statement, a semidefinite solver, or anything about
//! P versus NP. Fixing the basis changes the problem; no instance of the free-basis
//! problem is solved here.
//!
//! The comparing checks take the helper under test as a parameter (`*_with`), so the tests
//! can pass a broken helper and see the check fail. Three refusal controls run in `main`.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type Q = BigRational;
pub type Mat = Vec<Vec<Q>>;
/// An n x n x n x n array, index ((p * n + q) * n + r) * n + s.
pub type Tensor = Vec<Q>;

pub const SEED: u64 = 20261113;

pub fn q(a: i64, b: i64) -> Q {
    Q::new(BigInt::from(a), BigInt::from(b))
}

fn zeros(rows: usize, cols: usize) -> Mat {
    vec![vec![Q::zero(); cols]; rows]
}

pub fn identity(n: usize) -> Mat {
    let mut m = zeros(n, n);
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = Q::one();
    }
    m
}

pub fn matmul(a: &Mat, b: &Mat) -> Mat {
    let (r, k, c) = (a.len(), b.len(), b[0].len());
    let mut out = zeros(r, c);
    for i in 0..r {
        for j in 0..c {
            let mut s = Q::zero();
            for t in 0..k {
                s += &a[i][t] * &b[t][j];
            }
            out[i][j] = s;
        }
    }
    out
}

pub fn transpose(a: &Mat) -> Mat {
    let mut out = zeros(a[0].len(), a.len());
    for (i, row) in a.iter().enumerate() {
        for (j, x) in row.iter().enumerate() {
            out[j][i] = x.clone();
        }
    }
    out
}

/// The rotation in the (i, j) plane with cosine a/h and sine b/h; a^2 + b^2 = h^2 is asserted.
pub fn givens(n: usize, i: usize, j: usize, (a, b, h): (i64, i64, i64)) -> Mat {
    assert_eq!(a * a + b * b, h * h, "not a Pythagorean triple");
    let mut m = identity(n);
    m[i][i] = q(a, h);
    m[j][j] = q(a, h);
    m[i][j] = q(-b, h);
    m[j][i] = q(b, h);
    m
}

pub fn column(m: &Mat, j: usize) -> Vec<Q> {
    m.iter().map(|row| row[j].clone()).collect()
}

pub fn dot(a: &[Q], b: &[Q]) -> Q {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(Q::zero(), |s, (x, y)| s + x * y)
}

pub fn projector(u: &[Q]) -> Mat {
    u.iter().map(|x| u.iter().map(|y| x * y).collect()).collect()
}

pub fn tensor_product(x: &Mat, y: &Mat) -> Tensor {
    let n = x.len();
    let mut out = Vec::with_capacity(n * n * n * n);
    for p in 0..n {
        for qq in 0..n {
            for r in 0..n {
                for s in 0..n {
                    out.push(&x[p][qq] * &y[r][s]);
                }
            }
        }
    }
    out
}

fn add_scaled(acc: &mut [Q], t: &[Q], s: &Q) {
    for (a, x) in acc.iter_mut().zip(t) {
        *a += s * x;
    }
}

pub fn combine(a: &Q, x: &Mat, b: &Q, y: &Mat) -> Mat {
    x.iter().zip(y).map(|(r, s)| r.iter().zip(s).map(|(u, v)| a * u + b * v).collect()).collect()
}

pub fn sub(a: &[Q], b: &[Q]) -> Tensor {
    a.iter().zip(b).map(|(x, y)| x - y).collect()
}

pub fn norm2(a: &[Q]) -> Q {
    dot(a, a)
}

/// The admitted basis: unit vectors, their projectors, and the B^2 tensors P_b (x) P_b'.
pub struct Basis {
    pub n: usize,
    pub vecs: Vec<Vec<Q>>,
    pub projectors: Vec<Mat>,
    /// index b * B + b'
    pub pairs: Vec<Tensor>,
}

impl Basis {
    pub fn new(vecs: Vec<Vec<Q>>) -> Basis {
        let n = vecs[0].len();
        let projectors: Vec<Mat> = vecs.iter().map(|u| projector(u)).collect();
        let mut pairs = Vec::new();
        for a in &projectors {
            for b in &projectors {
                pairs.push(tensor_product(a, b));
            }
        }
        Basis { n, vecs, projectors, pairs }
    }

    pub fn size(&self) -> usize {
        self.vecs.len()
    }

    pub fn all_unit(&self) -> bool {
        self.vecs.iter().all(|u| dot(u, u) == Q::one())
    }

    /// K[b][d] = (u_b . u_d)^2, the Frobenius Gram matrix of the projectors.
    pub fn k_matrix(&self) -> Mat {
        self.vecs
            .iter()
            .map(|u| {
                self.vecs
                    .iter()
                    .map(|v| {
                        let d = dot(u, v);
                        &d * &d
                    })
                    .collect()
            })
            .collect()
    }
}

/// The model as written: sum over columns c of X_c (x) X_c with X_c = sum_b w[b][c] P_b.
pub fn model_from_weights(basis: &Basis, w: &Mat) -> Tensor {
    let n = basis.n;
    let mut acc = vec![Q::zero(); n * n * n * n];
    for c in 0..w[0].len() {
        let mut x = zeros(n, n);
        for (b, p) in basis.projectors.iter().enumerate() {
            x = combine(&Q::one(), &x, &w[b][c], p);
        }
        add_scaled(&mut acc, &tensor_product(&x, &x), &Q::one());
    }
    acc
}

/// The model in the Gram variable: sum_{b,b'} G[b][b'] P_b (x) P_b'.
pub fn model_from_gram(basis: &Basis, g: &Mat) -> Tensor {
    let n = basis.n;
    let size = basis.size();
    let mut acc = vec![Q::zero(); n * n * n * n];
    for b in 0..size {
        for d in 0..size {
            add_scaled(&mut acc, &basis.pairs[b * size + d], &g[b][d]);
        }
    }
    acc
}

/// G = w w^T.
pub fn gram(w: &Mat) -> Mat {
    matmul(w, &transpose(w))
}

pub fn flatten(g: &Mat) -> Vec<Q> {
    g.iter().flatten().cloned().collect()
}

pub fn unflatten(v: &[Q], size: usize) -> Mat {
    v.chunks(size).map(|c| c.to_vec()).collect()
}

/// A[(b,b'),(d,d')] = <P_b (x) P_b', P_d (x) P_d'>, taken from the tensors themselves.
pub fn normal_matrix(basis: &Basis) -> Mat {
    basis.pairs.iter().map(|x| basis.pairs.iter().map(|y| dot(x, y)).collect()).collect()
}

/// K (x) K, the same matrix by the closed form.
pub fn kron(k: &Mat) -> Mat {
    let size = k.len();
    let mut out = zeros(size * size, size * size);
    for b in 0..size {
        for b2 in 0..size {
            for d in 0..size {
                for d2 in 0..size {
                    out[b * size + b2][d * size + d2] = &k[b][d] * &k[b2][d2];
                }
            }
        }
    }
    out
}

pub fn normal_rhs(basis: &Basis, target: &[Q]) -> Vec<Q> {
    basis.pairs.iter().map(|x| dot(x, target)).collect()
}

/// Half the gradient of |M(G) - T|^2 in G, read off the residual tensor.
pub fn gradient_from_residual(basis: &Basis, g: &Mat, target: &[Q]) -> Vec<Q> {
    let residual = sub(&model_from_gram(basis, g), target);
    basis.pairs.iter().map(|x| dot(x, &residual)).collect()
}

pub fn objective(basis: &Basis, g: &Mat, target: &[Q]) -> Q {
    norm2(&sub(&model_from_gram(basis, g), target))
}

pub fn apply(a: &Mat, v: &[Q]) -> Vec<Q> {
    a.iter().map(|row| dot(row, v)).collect()
}

/// Rank by exact elimination.
pub fn rank(m: &Mat) -> usize {
    let mut a = m.clone();
    let (rows, cols) = (a.len(), a[0].len());
    let mut r = 0;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let Some(p) = (r..rows).find(|&i| !a[i][c].is_zero()) else { continue };
        a.swap(r, p);
        for i in (r + 1)..rows {
            if a[i][c].is_zero() {
                continue;
            }
            let f = &a[i][c] / &a[r][c];
            for j in c..cols {
                let t = &f * &a[r][j];
                a[i][j] -= t;
            }
        }
        r += 1;
    }
    r
}

/// The unique solution of a x = b, or None when a is singular.
pub fn solve(a: &Mat, b: &[Q]) -> Option<Vec<Q>> {
    let n = a.len();
    let mut m: Mat = a.iter().zip(b).map(|(row, x)| row.iter().cloned().chain([x.clone()]).collect()).collect();
    for c in 0..n {
        let p = (c..n).find(|&i| !m[i][c].is_zero())?;
        m.swap(c, p);
        let pivot = m[c][c].clone();
        for x in m[c].iter_mut() {
            *x = &*x / &pivot;
        }
        for i in 0..n {
            if i == c || m[i][c].is_zero() {
                continue;
            }
            let f = m[i][c].clone();
            for j in c..=n {
                let t = &f * &m[c][j];
                m[i][j] -= t;
            }
        }
    }
    Some(m.into_iter().map(|row| row[n].clone()).collect())
}

pub fn is_symmetric(g: &Mat) -> bool {
    (0..g.len()).all(|i| (0..g.len()).all(|j| g[i][j] == g[j][i]))
}

/// Exact positive semidefiniteness of a symmetric matrix, by symmetric elimination: a
/// negative pivot refuses, and a zero pivot must come with a zero row.
pub fn is_psd(g: &Mat) -> bool {
    if !is_symmetric(g) {
        return false;
    }
    let mut a = g.clone();
    let n = a.len();
    for k in 0..n {
        if a[k][k].is_negative() {
            return false;
        }
        if a[k][k].is_zero() {
            if (k..n).any(|j| !a[k][j].is_zero()) {
                return false;
            }
            continue;
        }
        for i in (k + 1)..n {
            let f = &a[i][k] / &a[k][k];
            for j in k..n {
                let t = &f * &a[k][j];
                a[i][j] -= t;
            }
        }
    }
    true
}

/// Small integers in -3..=3 from a fixed 64-bit linear congruential generator.
pub struct Lcg(pub u64);

impl Lcg {
    pub fn small(&mut self) -> i64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % 7) as i64 - 3
    }

    pub fn matrix(&mut self, rows: usize, cols: usize) -> Mat {
        (0..rows).map(|_| (0..cols).map(|_| q(self.small(), 1)).collect()).collect()
    }

    pub fn symmetric(&mut self, size: usize) -> Mat {
        let m = self.matrix(size, size);
        combine(&Q::one(), &m, &Q::one(), &transpose(&m))
    }
}

// --- the two instances ---

pub const N_A: usize = 4;
pub const B_A: usize = 5;
pub const C_A: usize = 2;
pub const BLOCKS_A: usize = 2;

/// n = 4, B = 5: four columns of one rational rotation and one column of another.
pub fn basis_a() -> Basis {
    let n = N_A;
    let q1 = [(0, 1, (3, 4, 5)), (1, 2, (5, 12, 13)), (2, 3, (8, 15, 17)), (0, 3, (3, 4, 5))]
        .iter()
        .fold(identity(n), |m, &(i, j, t)| matmul(&m, &givens(n, i, j, t)));
    let q2 = [(0, 2, (7, 24, 25)), (1, 3, (20, 21, 29)), (0, 1, (5, 12, 13))]
        .iter()
        .fold(identity(n), |m, &(i, j, t)| matmul(&m, &givens(n, i, j, t)));
    let mut vecs: Vec<Vec<Q>> = (0..n).map(|j| column(&q1, j)).collect();
    vecs.push(column(&q2, 0));
    Basis::new(vecs)
}

/// The known weights of the blocks of instance A, B x C each.
pub fn weights_a() -> Vec<Mat> {
    let mut rng = Lcg(SEED);
    (0..BLOCKS_A).map(|_| rng.matrix(B_A, C_A)).collect()
}

/// n = 2, B = 4: two orthonormal pairs, so P_0 + P_1 = I = P_2 + P_3.
pub fn basis_b() -> Basis {
    Basis::new(vec![
        vec![q(1, 1), q(0, 1)],
        vec![q(0, 1), q(1, 1)],
        vec![q(3, 5), q(4, 5)],
        vec![q(4, 5), q(-3, 5)],
    ])
}

pub const C_B: usize = 2;

pub fn weights_b() -> Mat {
    Lcg(SEED + 1).matrix(4, C_B)
}

/// k with sum_b k[b] P_b = 0 on instance B.
pub fn dependency_b() -> Vec<Q> {
    vec![q(1, 1), q(1, 1), q(-1, 1), q(-1, 1)]
}

// --- checks ---

/// The basis vectors have norm exactly 1.
pub fn check_unit_basis() -> bool {
    basis_a().all_unit() && basis_b().all_unit()
}

/// sum_c X_c (x) X_c = sum_{b,b'} G[b][b'] P_b (x) P_b' with G from `gram_of`.
pub fn check_expansion_with(gram_of: &dyn Fn(&Mat) -> Mat) -> bool {
    let basis = basis_a();
    weights_a().iter().all(|w| model_from_weights(&basis, w) == model_from_gram(&basis, &gram_of(w)))
        && model_from_weights(&basis_b(), &weights_b()) == model_from_gram(&basis_b(), &gram_of(&weights_b()))
}

pub fn check_expansion() -> bool {
    check_expansion_with(&gram)
}

/// `model` is additive and homogeneous in its matrix argument, on symmetric arguments that
/// need not be positive semidefinite.
pub fn check_linear_with(model: &dyn Fn(&Basis, &Mat) -> Tensor) -> bool {
    let basis = basis_a();
    let mut rng = Lcg(SEED + 2);
    let coefficients = [(q(2, 3), q(-5, 7)), (q(1, 1), q(1, 1)), (q(-3, 1), q(1, 4))];
    coefficients.iter().all(|(a, b)| {
        let (g1, g2) = (rng.symmetric(B_A), rng.symmetric(B_A));
        let lhs = model(&basis, &combine(a, &g1, b, &g2));
        let mut rhs = vec![Q::zero(); lhs.len()];
        add_scaled(&mut rhs, &model(&basis, &g1), a);
        add_scaled(&mut rhs, &model(&basis, &g2), b);
        lhs == rhs
    })
}

pub fn check_linear_in_gram() -> bool {
    check_linear_with(&model_from_gram)
}

/// In the weights the model is quadratic: doubling w multiplies it by 4, and it is not additive.
pub fn check_not_linear_in_weights() -> bool {
    let basis = basis_a();
    let ws = weights_a();
    let (w1, w2) = (&ws[0], &ws[1]);
    let (m1, m2) = (model_from_weights(&basis, w1), model_from_weights(&basis, w2));
    let doubled = model_from_weights(&basis, &combine(&q(2, 1), w1, &Q::zero(), w1));
    let four: Tensor = m1.iter().map(|x| x * q(4, 1)).collect();
    let two: Tensor = m1.iter().map(|x| x * q(2, 1)).collect();
    let sum = model_from_weights(&basis, &combine(&Q::one(), w1, &Q::one(), w2));
    let added: Tensor = m1.iter().zip(&m2).map(|(x, y)| x + y).collect();
    doubled == four && doubled != two && sum != added
}

/// The normal equations are A g = c with one matrix A = K (x) K that does not depend on G:
/// the gradient read off the residual equals A g - c at every tried G.
pub fn check_normal_equations_with(gradient: &dyn Fn(&Basis, &Mat, &[Q]) -> Vec<Q>) -> bool {
    let basis = basis_a();
    let a = normal_matrix(&basis);
    if a != kron(&basis.k_matrix()) || !is_symmetric(&a) {
        return false;
    }
    let mut rng = Lcg(SEED + 3);
    weights_a().iter().all(|w| {
        let target = model_from_weights(&basis, w);
        let c = normal_rhs(&basis, &target);
        (0..3).all(|_| {
            let g = rng.symmetric(B_A);
            let predicted: Vec<Q> = apply(&a, &flatten(&g)).iter().zip(&c).map(|(x, y)| x - y).collect();
            gradient(&basis, &g, &target) == predicted
        })
    })
}

pub fn check_normal_equations() -> bool {
    check_normal_equations_with(&gradient_from_residual)
}

/// t f(G1) + (1 - t) f(G2) - f(t G1 + (1 - t) G2) = t (1 - t) |M(G1 - G2)|^2, which is >= 0
/// for t in [0, 1]: the objective is convex along every tried segment.
pub fn check_convex_along_segments() -> bool {
    let basis = basis_a();
    let target = model_from_weights(&basis, &weights_a()[0]);
    let mut rng = Lcg(SEED + 4);
    [q(1, 2), q(1, 3), q(9, 10), q(0, 1), q(1, 1)].iter().all(|t| {
        let (g1, g2) = (rng.symmetric(B_A), rng.symmetric(B_A));
        let s = Q::one() - t;
        let mid = combine(t, &g1, &s, &g2);
        let gap = t * objective(&basis, &g1, &target) + &s * objective(&basis, &g2, &target) - objective(&basis, &mid, &target);
        let diff = combine(&Q::one(), &g1, &q(-1, 1), &g2);
        gap == t * &s * norm2(&model_from_gram(&basis, &diff)) && !gap.is_negative()
    })
}

/// The true G of each block is feasible (symmetric, positive semidefinite, rank C) and has
/// zero residual; it solves the normal equations.
pub fn check_true_gram_with(gram_of: &dyn Fn(&Mat) -> Mat) -> bool {
    let basis = basis_a();
    let a = normal_matrix(&basis);
    weights_a().iter().all(|w| {
        let target = model_from_weights(&basis, w);
        let g = gram_of(w);
        is_psd(&g)
            && rank(&g) == C_A
            && objective(&basis, &g, &target).is_zero()
            && apply(&a, &flatten(&g)) == normal_rhs(&basis, &target)
    })
}

pub fn check_true_gram() -> bool {
    check_true_gram_with(&gram)
}

/// On instance A the projector pairs are independent (rank K = B), so the normal equations
/// have exactly one solution, and it is the true G.
pub fn check_unique_when_independent() -> bool {
    let basis = basis_a();
    let a = normal_matrix(&basis);
    rank(&basis.k_matrix()) == B_A
        && rank(&a) == B_A * B_A
        && weights_a().iter().all(|w| {
            let target = model_from_weights(&basis, w);
            solve(&a, &normal_rhs(&basis, &target)) == Some(flatten(&gram(w)))
        })
}

/// The rank bound can bind. A target built from weights with C + 1 columns has the unique
/// zero-residual G of rank C + 1 on instance A, so no B x C weights reach zero residual.
pub fn check_rank_bound_binds() -> bool {
    let basis = basis_a();
    let wide = Lcg(SEED + 5).matrix(B_A, C_A + 1);
    let target = model_from_weights(&basis, &wide);
    let Some(solution) = solve(&normal_matrix(&basis), &normal_rhs(&basis, &target)) else { return false };
    let g = unflatten(&solution, B_A);
    g == gram(&wide) && is_psd(&g) && rank(&g) == C_A + 1 && objective(&basis, &g, &target).is_zero()
}

/// The weights are not determined by G: w and w R, for a rotation R of the columns, differ
/// and give the same G and the same tensor.
pub fn check_weights_not_unique() -> bool {
    let basis = basis_a();
    let rotation = givens(C_A, 0, 1, (3, 4, 5));
    weights_a().iter().all(|w| {
        let turned = matmul(w, &rotation);
        turned != *w && gram(&turned) == gram(w) && model_from_weights(&basis, &turned) == model_from_weights(&basis, w)
    })
}

/// On instance B the projectors are dependent (rank K = 3 < 4). N = k k^T is positive
/// semidefinite with M(N) = 0, so G + t N is feasible for the relaxation with zero residual
/// for every tried t >= 0: the relaxed optimum is not unique, and it contains points of
/// rank C + 1 next to the rank-C point.
pub fn check_relaxed_optimum_not_unique() -> bool {
    let basis = basis_b();
    let k = dependency_b();
    let mut combo = zeros(basis.n, basis.n);
    for (c, p) in k.iter().zip(&basis.projectors) {
        combo = combine(&Q::one(), &combo, c, p);
    }
    let n_mat: Mat = k.iter().map(|x| k.iter().map(|y| x * y).collect()).collect();
    let w = weights_b();
    let g = gram(&w);
    let target = model_from_weights(&basis, &w);
    flatten(&combo).iter().all(|x| x.is_zero())
        && rank(&basis.k_matrix()) == 3
        && is_psd(&n_mat)
        && model_from_gram(&basis, &n_mat).iter().all(|x| x.is_zero())
        && is_psd(&g)
        && rank(&g) == C_B
        && objective(&basis, &g, &target).is_zero()
        && [q(1, 2), q(1, 1), q(7, 1)].iter().all(|t| {
            let moved = combine(&Q::one(), &g, t, &n_mat);
            moved != g && is_psd(&moved) && rank(&moved) == C_B + 1 && objective(&basis, &moved, &target).is_zero()
        })
}

// --- refusal controls ---

/// A true G with one diagonal entry raised by 1 has a nonzero residual.
pub fn control_perturbed_gram_is_refused() -> bool {
    !check_true_gram_with(&|w| {
        let mut g = gram(w);
        g[0][0] += Q::one();
        g
    })
}

/// A Gram matrix missing the last column of the weights fails the expansion.
pub fn control_truncated_gram_is_refused() -> bool {
    !check_expansion_with(&|w| {
        let cut: Mat = w.iter().map(|row| row[..row.len() - 1].to_vec()).collect();
        gram(&cut)
    })
}

/// The semidefiniteness test refuses an indefinite matrix, a zero pivot with a nonzero row,
/// and an unsymmetric matrix, and accepts a singular semidefinite one.
pub fn control_psd_test() -> bool {
    let m = |rows: &[&[i64]]| -> Mat { rows.iter().map(|r| r.iter().map(|&x| q(x, 1)).collect()).collect() };
    !is_psd(&m(&[&[1, 0], &[0, -1]]))
        && !is_psd(&m(&[&[0, 1], &[1, 0]]))
        && !is_psd(&m(&[&[1, 1], &[0, 1]]))
        && is_psd(&m(&[&[1, 1], &[1, 1]]))
        && is_psd(&m(&[&[0, 0], &[0, 3]]))
}

pub fn checks() -> Vec<(&'static str, fn() -> bool)> {
    vec![
        ("basis vectors have norm exactly 1 (n = 4, B = 5 and n = 2, B = 4)", check_unit_basis),
        ("sum_c X_c (x) X_c = sum G[b][b'] P_b (x) P_b' with G = w w^T", check_expansion),
        ("fixed basis: the model is linear in G", check_linear_in_gram),
        ("the model is quadratic, not linear, in the weights", check_not_linear_in_weights),
        ("fixed basis: normal equations A g = c with A = K (x) K independent of G", check_normal_equations),
        ("fixed basis: the squared residual is convex along the tried segments", check_convex_along_segments),
        ("true G is symmetric, positive semidefinite, of rank C, with zero residual", check_true_gram),
        ("independent projector pairs: the normal equations have the true G as only solution", check_unique_when_independent),
        ("rank bound binds: a rank C + 1 target has no zero-residual B x C weights", check_rank_bound_binds),
        ("weights are not determined by G (column rotation)", check_weights_not_unique),
        ("dependent projectors: zero-residual semidefinite G of ranks C and C + 1", check_relaxed_optimum_not_unique),
        ("control: a perturbed G is refused", control_perturbed_gram_is_refused),
        ("control: a truncated Gram matrix is refused", control_truncated_gram_is_refused),
        ("control: the semidefiniteness test refuses indefinite input", control_psd_test),
    ]
}

pub fn main() -> i32 {
    let mut ok = true;
    for (name, check) in checks() {
        let passed = check();
        ok &= passed;
        println!("{} {name}", if passed { "PASS" } else { "FAIL" });
    }
    if ok {
        0
    } else {
        1
    }
}
