//! Exact rational replay of the Ravera Dressing Field Method (DFM) finite-to-continuum dossier.
//! AuthorityEffect: None.
//!
//! Nine pillars over Q and Q(i), each a finite exact check on the diamond graph G_diam
//! (|V| = 4, |E| = 5, b_1 = 2) or on small fixed matrices:
//!
//! 1. Abelian spanning-tree dressing, first Symanzik polynomial U_G, GL(2, Z) tree changes.
//! 2. Two-stage Borel dressing N <| B_2(Q) -> T_2(Q); artificial versus substantial holonomy.
//! 3. Tree momentum routing, second Symanzik 2-forest polynomial F_0, BPHZ pole cancellation.
//! 4. Tree-dressed Dirac correlator gauge invariance; Cl_{1,3}(Q(i)) Ward-Takahashi identity.
//! 5. Page-Wootters clock dressing D^dagger W D = S_C x I_S over Q(i).
//! 6. Electroweak doublet dressing, Weinberg projectors, rho_EW = 1, N_c = 3 anomaly cancellation.
//! 7. CKM rephasing on K_{N_g,N_g}; Jarlskog invariant 5184/78125 on all nine quartets.
//! 8. SU(3) spanning-tree dressing versus 64 anchored Klein-group Landau-Gribov copies.
//! 9. Cartan-Regge Lorentz tetrad dressing around simplicial 2-hinges; discrete Bianchi identity.
//!
//! This crate replaces the Python module `ravera_dfm.py` (removed from the repository): the
//! dossier it prints is byte-identical to the Python module's `json.dumps(..., default=str,
//! indent=2)` output, recorded in `dag/derivations/evidence/ravera_dfm/dossier.json` and compared by a test.
//! Scope: these are checks on the fixed instances written below, not theorems for all graphs,
//! groups or connections; every rational is exact (BigRational), nothing is floating point.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde_json::{json, Map, Value};
use std::collections::VecDeque;

pub type Q = BigRational;

pub fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

fn qi64(n: i64) -> Q {
    q(n, 1)
}

/// The text Python's `str(Fraction)` gives: "n" or "n/d".
pub fn qs(x: &Q) -> Value {
    json!(x.to_string())
}

/// Exact Gaussian rational re + i * im in Q(i).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Qi {
    pub re: Q,
    pub im: Q,
}

impl Qi {
    pub fn new(re: Q, im: Q) -> Self {
        Qi { re, im }
    }
    pub fn real(re: Q) -> Self {
        Qi { re, im: Q::zero() }
    }
    pub fn zero() -> Self {
        Qi::real(Q::zero())
    }
    pub fn one() -> Self {
        Qi::real(Q::one())
    }
    pub fn i_unit() -> Self {
        Qi::new(Q::zero(), Q::one())
    }
    pub fn conj(&self) -> Self {
        Qi::new(self.re.clone(), -self.im.clone())
    }
    pub fn norm_sq(&self) -> Q {
        &self.re * &self.re + &self.im * &self.im
    }
    /// Inverse; `None` for zero.
    pub fn inv(&self) -> Option<Self> {
        let n = self.norm_sq();
        if n.is_zero() {
            return None;
        }
        Some(Qi::new(&self.re / &n, -&self.im / &n))
    }
    fn inv_nz(&self) -> Self {
        self.inv().expect("fixed unit-modulus fixture is nonzero")
    }
    pub fn add(&self, o: &Qi) -> Qi {
        Qi::new(&self.re + &o.re, &self.im + &o.im)
    }
    pub fn sub(&self, o: &Qi) -> Qi {
        Qi::new(&self.re - &o.re, &self.im - &o.im)
    }
    pub fn neg(&self) -> Qi {
        Qi::new(-self.re.clone(), -self.im.clone())
    }
    pub fn mul(&self, o: &Qi) -> Qi {
        Qi::new(&self.re * &o.re - &self.im * &o.im, &self.re * &o.im + &self.im * &o.re)
    }
}

fn qi(a: (i64, i64), b: (i64, i64)) -> Qi {
    Qi::new(q(a.0, a.1), q(b.0, b.1))
}

fn qr(a: (i64, i64)) -> Qi {
    Qi::real(q(a.0, a.1))
}

// ---- the diamond graph ------------------------------------------------------------------------

pub const DIAMOND_VERTICES: usize = 4;
pub const DIAMOND_EDGES: [(usize, usize); 5] = [(0, 1), (0, 2), (1, 3), (2, 3), (1, 2)];
const M: usize = DIAMOND_EDGES.len();

fn connected_components(active: &[usize]) -> Vec<Vec<usize>> {
    let mut adj = vec![Vec::new(); DIAMOND_VERTICES];
    for &i in active {
        let (u, v) = DIAMOND_EDGES[i];
        adj[u].push(v);
        adj[v].push(u);
    }
    let mut seen = [false; DIAMOND_VERTICES];
    let mut comps = Vec::new();
    for s in 0..DIAMOND_VERTICES {
        if seen[s] {
            continue;
        }
        seen[s] = true;
        let mut queue = VecDeque::from([s]);
        let mut comp = vec![s];
        while let Some(c) = queue.pop_front() {
            for &n in &adj[c] {
                if !seen[n] {
                    seen[n] = true;
                    comp.push(n);
                    queue.push_back(n);
                }
            }
        }
        comp.sort_unstable();
        comps.push(comp);
    }
    comps
}

/// All 8 spanning trees (tree_edges, cotree_edges), in bitmask order.
pub fn spanning_trees() -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut out = Vec::new();
    for mask in 0u32..(1 << M) {
        let tree: Vec<usize> = (0..M).filter(|i| mask >> i & 1 == 1).collect();
        if tree.len() == DIAMOND_VERTICES - 1 && connected_components(&tree).len() == 1 {
            out.push((tree, (0..M).filter(|i| mask >> i & 1 == 0).collect()));
        }
    }
    out
}

/// All 10 spanning 2-forests (forest_edges, cut_edges, component of vertex 0), in bitmask order.
pub fn two_forests() -> Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> {
    let mut out = Vec::new();
    for mask in 0u32..(1 << M) {
        let forest: Vec<usize> = (0..M).filter(|i| mask >> i & 1 == 1).collect();
        if forest.len() == DIAMOND_VERTICES - 2 {
            let comps = connected_components(&forest);
            if comps.len() == 2 {
                let cut = (0..M).filter(|i| mask >> i & 1 == 0).collect();
                let v1 = if comps[0].contains(&0) { comps[0].clone() } else { comps[1].clone() };
                out.push((forest, cut, v1));
            }
        }
    }
    out
}

/// The unique vertex path from `start` to `target` along `tree` (breadth-first).
pub fn tree_path(tree: &[usize], start: usize, target: usize) -> Vec<usize> {
    if start == target {
        return vec![start];
    }
    let mut adj = vec![Vec::new(); DIAMOND_VERTICES];
    for &e in tree {
        let (u, v) = DIAMOND_EDGES[e];
        adj[u].push(v);
        adj[v].push(u);
    }
    let mut prev = [usize::MAX; DIAMOND_VERTICES];
    let mut seen = [false; DIAMOND_VERTICES];
    seen[start] = true;
    let mut queue = VecDeque::from([start]);
    while let Some(c) = queue.pop_front() {
        if c == target {
            break;
        }
        for &n in &adj[c] {
            if !seen[n] {
                seen[n] = true;
                prev[n] = c;
                queue.push_back(n);
            }
        }
    }
    let mut path = Vec::new();
    let mut node = target;
    loop {
        path.push(node);
        if node == start || prev[node] == usize::MAX {
            break;
        }
        node = prev[node];
    }
    path.reverse();
    path
}

/// Steps along the tree path from vertex 0 to `v`: (tree edge, +1 if traversed forward, -1 if backward).
fn steps(tree: &[usize], v: usize) -> Vec<(usize, bool)> {
    let path = tree_path(tree, 0, v);
    let mut out = Vec::new();
    for w in path.windows(2) {
        let (a, b) = (w[0], w[1]);
        for &te in tree {
            if DIAMOND_EDGES[te] == (a, b) {
                out.push((te, true));
            } else if DIAMOND_EDGES[te] == (b, a) {
                out.push((te, false));
            }
        }
    }
    out
}

/// Fundamental cycle vector C_T(c) in C_1(G_diam; Q) for the chord `c`.
pub fn fundamental_cycle(tree: &[usize], chord: usize) -> Vec<Q> {
    let mut vec = vec![Q::zero(); M];
    vec[chord] = Q::one();
    let (u, v) = DIAMOND_EDGES[chord];
    let path = tree_path(tree, v, u);
    for w in path.windows(2) {
        let (a, b) = (w[0], w[1]);
        for &te in tree {
            if DIAMOND_EDGES[te] == (a, b) {
                vec[te] = Q::one();
            } else if DIAMOND_EDGES[te] == (b, a) {
                vec[te] = -Q::one();
            }
        }
    }
    vec
}

fn obj(pairs: Vec<(&str, Value)>) -> Value {
    Value::Object(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect::<Map<_, _>>())
}

// ---- pillar 1 ---------------------------------------------------------------------------------

pub fn pillar1() -> Value {
    let trees = spanning_trees();
    let alphas: Vec<Q> = [2, 3, 5, 7, 11].iter().map(|&a| qi64(a)).collect();
    let u_unit = qi64(trees.len() as i64);
    let u_prime: Q = trees.iter().map(|(_, c)| &alphas[c[0]] * &alphas[c[1]]).sum();
    let a_conn = [q(3, 7), q(-5, 7), q(2, 7), q(11, 7), q(-4, 7)];
    let lam = [q(0, 1), q(2, 5), q(-3, 5), q(4, 5)];
    let a_gauged: Vec<Q> = DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| &a_conn[i] + (&lam[v] - &lam[u])).collect();
    let mut tree_zero = true;
    let mut gauge_inv = true;
    for (tree, _) in &trees {
        let mut uo = vec![Q::zero(); DIAMOND_VERTICES];
        let mut ug = vec![Q::zero(); DIAMOND_VERTICES];
        for v in 0..DIAMOND_VERTICES {
            for (te, fwd) in steps(tree, v) {
                if fwd {
                    uo[v] += &a_conn[te];
                    ug[v] += &a_gauged[te];
                } else {
                    uo[v] -= &a_conn[te];
                    ug[v] -= &a_gauged[te];
                }
            }
        }
        let d_o: Vec<Q> = DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| &a_conn[i] - (&uo[v] - &uo[u])).collect();
        let d_g: Vec<Q> = DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| &a_gauged[i] - (&ug[v] - &ug[u])).collect();
        if tree.iter().any(|&te| !d_o[te].is_zero() || !d_g[te].is_zero()) {
            tree_zero = false;
        }
        if d_o != d_g {
            gauge_inv = false;
        }
    }
    let (t0, c0) = &trees[0];
    let c_mat: Vec<Vec<Q>> = c0.iter().map(|&c| fundamental_cycle(t0, c)).collect();
    let unimodular = trees.iter().all(|(_, cp)| {
        let det = &c_mat[0][cp[0]] * &c_mat[1][cp[1]] - &c_mat[0][cp[1]] * &c_mat[1][cp[0]];
        det.abs().is_one()
    });
    obj(vec![
        ("spanning_tree_count", json!(trees.len())),
        ("first_betti_number", json!(M - DIAMOND_VERTICES + 1)),
        ("u_diamond_unit", qs(&u_unit)),
        ("u_diamond_prime_weights", qs(&u_prime)),
        ("all_tree_edges_neutralized", json!(tree_zero)),
        ("dressed_connection_gauge_invariant", json!(gauge_inv)),
        ("all_tree_changes_unimodular_gl2z", json!(unimodular)),
    ])
}

// ---- pillar 2: upper-triangular 2x2 matrices [[a0, a1], [0, a2]] in B_2(Q) ---------------------

type B2 = [Q; 3];

fn b2(a: i64, b: i64, c: i64) -> B2 {
    [qi64(a), qi64(b), qi64(c)]
}

fn b2_mul(a: &B2, b: &B2) -> B2 {
    [&a[0] * &b[0], &a[0] * &b[1] + &a[1] * &b[2], &a[2] * &b[2]]
}

fn b2_inv(a: &B2) -> B2 {
    [Q::one() / &a[0], -&a[1] / (&a[0] * &a[2]), Q::one() / &a[2]]
}

fn b2_vertex_holonomies(tree: &[usize], links: &[B2]) -> Vec<B2> {
    (0..DIAMOND_VERTICES)
        .map(|v| {
            steps(tree, v).into_iter().fold(b2(1, 0, 1), |hol, (te, fwd)| {
                if fwd { b2_mul(&links[te], &hol) } else { b2_mul(&b2_inv(&links[te]), &hol) }
            })
        })
        .collect()
}

pub fn pillar2() -> Value {
    let id = b2(1, 0, 1);
    let trees = spanning_trees();
    let (tree0, cotree0) = &trees[0];
    let g_art = [id.clone(), b2(2, 3, 5), b2(3, -2, 7), b2(5, 4, 11)];
    let u_art: Vec<B2> = DIAMOND_EDGES.iter().map(|&(u, v)| b2_mul(&g_art[v], &b2_inv(&g_art[u]))).collect();
    let mut u_sub = u_art.clone();
    u_sub[cotree0[0]] = b2_mul(&b2(2, 1, 3), &u_art[cotree0[0]]);
    let dress = |links: &[B2]| -> Vec<B2> {
        let uv = b2_vertex_holonomies(tree0, links);
        DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| b2_mul(&b2_inv(&uv[v]), &b2_mul(&links[i], &uv[u]))).collect()
    };
    let d_art = dress(&u_art);
    let d_sub = dress(&u_sub);
    let u_full = b2_vertex_holonomies(tree0, &u_sub);
    let t_diag: Vec<B2> = u_full.iter().map(|m| [m[0].clone(), Q::zero(), m[2].clone()]).collect();
    let u_unip: Vec<B2> = (0..DIAMOND_VERTICES).map(|v| b2_mul(&u_full[v], &b2_inv(&t_diag[v]))).collect();
    let stage1: Vec<B2> = DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| b2_mul(&b2_inv(&u_unip[v]), &b2_mul(&u_sub[i], &u_unip[u]))).collect();
    let stage2: Vec<B2> = DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| b2_mul(&b2_inv(&t_diag[v]), &b2_mul(&stage1[i], &t_diag[u]))).collect();
    obj(vec![
        ("artificial_all_edges_neutralized", json!(d_art.iter().all(|e| *e == id))),
        ("substantial_tree_edges_neutralized", json!(tree0.iter().all(|&te| d_sub[te] == id))),
        ("substantial_cotree_holonomy_nontrivial", json!(d_sub[cotree0[0]] != id)),
        ("stage1_all_in_unipotent_normal_subgroup", json!(u_unip.iter().all(|m| m[0].is_one() && m[2].is_one()))),
        ("stage1_tree_reduced_to_diagonal_torus", json!(tree0.iter().all(|&te| stage1[te][1].is_zero()))),
        ("two_stage_factorization_matches_full_tree_dressing", json!(stage2 == d_sub)),
    ])
}

// ---- pillar 3 ---------------------------------------------------------------------------------

/// Diamond Symanzik values with weights (2, 3, 5, 7, 11) and the fixed external momenta:
/// U = 247 and F_0 = 31153 over 10 spanning 2-forests; the BPHZ regular value is 9/25.

pub fn pillar3() -> Value {
    let trees = spanning_trees();
    let forests = two_forests();
    let alphas: Vec<Q> = [2, 3, 5, 7, 11].iter().map(|&a| qi64(a)).collect();
    let q_ext = [(qi64(2), qi64(1)), (qi64(-1), qi64(3)), (qi64(4), qi64(-2)), (qi64(-5), qi64(-2))];
    let u_dia: Q = trees.iter().map(|(_, c)| &alphas[c[0]] * &alphas[c[1]]).sum();
    let mut f0 = Q::zero();
    for (_, cut, v1) in &forests {
        let prod = &alphas[cut[0]] * &alphas[cut[1]] * &alphas[cut[2]];
        let qx: Q = v1.iter().map(|&v| q_ext[v].0.clone()).sum();
        let qy: Q = v1.iter().map(|&v| q_ext[v].1.clone()).sum();
        f0 += prod * (&qx * &qx + &qy * &qy);
    }
    let mut all_match = true;
    for (tree, cotree) in &trees {
        let mut p = vec![(Q::zero(), Q::zero()); M];
        for (k, &te) in tree.iter().enumerate() {
            let rem: Vec<usize> = tree.iter().enumerate().filter(|(j, _)| *j != k).map(|(_, &e)| e).collect();
            let comps = connected_components(&rem);
            let v = DIAMOND_EDGES[te].1;
            let comp = if comps[0].contains(&v) { &comps[0] } else { &comps[1] };
            p[te] = (comp.iter().map(|&w| q_ext[w].0.clone()).sum(), comp.iter().map(|&w| q_ext[w].1.clone()).sum());
        }
        let c0 = fundamental_cycle(tree, cotree[0]);
        let c1 = fundamental_cycle(tree, cotree[1]);
        let form = |a: &[Q], b: &[Q]| -> Q { (0..M).map(|e| &a[e] * &alphas[e] * &b[e]).sum() };
        let (m00, m01, m11) = (form(&c0, &c0), form(&c0, &c1), form(&c1, &c1));
        let u_dfm = &m00 * &m11 - &m01 * &m01;
        let energy: Q = (0..M).map(|e| &alphas[e] * (&p[e].0 * &p[e].0 + &p[e].1 * &p[e].1)).sum();
        let mut loop_corr = Q::zero();
        for mu in 0..2 {
            let comp = |e: usize| if mu == 0 { p[e].0.clone() } else { p[e].1.clone() };
            let r0: Q = (0..M).map(|e| &c0[e] * &alphas[e] * comp(e)).sum();
            let r1: Q = (0..M).map(|e| &c1[e] * &alphas[e] * comp(e)).sum();
            loop_corr += (&m11 * &r0 * &r0 - qi64(2) * &m01 * &r0 * &r1 + &m00 * &r1 * &r1) / &u_dfm;
        }
        let f0_dfm = &u_dfm * (energy - loop_corr);
        if u_dfm != u_dia || f0_dfm != f0 {
            all_match = false;
        }
    }
    let z = q(3, 5);
    let mut poles_cancel = true;
    for l1 in [q(1, 2), q(1, 10), q(1, 1000)] {
        for l2 in [q(1, 3), q(1, 20), q(1, 1000)] {
            let k = |l: &Q, zz: &Q| (Q::one() + zz * l) / (l * (Q::one() + l));
            let (k1z, k10, k2z, k20) = (k(&l1, &z), k(&l1, &Q::zero()), k(&l2, &z), k(&l2, &Q::zero()));
            let r_sum = &k1z * &k2z - &k1z * &k20 - &k10 * &k2z + &k10 * &k20;
            let r_reg = (&z / (Q::one() + &l1)) * (&z / (Q::one() + &l2));
            if r_sum != r_reg {
                poles_cancel = false;
            }
        }
    }
    obj(vec![
        ("diamond_two_forest_count", json!(forests.len())),
        ("diamond_u", qs(&u_dia)),
        ("diamond_f0", qs(&f0)),
        ("dfm_all_eight_trees_match_f0_and_u", json!(all_match)),
        ("bphz_uv_boundary_poles_cancel_identically", json!(poles_cancel)),
        ("bphz_uv_boundary_regular_value_at_zero", qs(&(&z * &z))),
    ])
}

// ---- generic small matrices over Q(i) and Q -----------------------------------------------------

type MQi = Vec<Vec<Qi>>;

fn m_id(n: usize) -> MQi {
    (0..n).map(|r| (0..n).map(|c| if r == c { Qi::one() } else { Qi::zero() }).collect()).collect()
}

fn m_mul(a: &MQi, b: &MQi) -> MQi {
    let n = a.len();
    (0..n).map(|r| (0..n).map(|c| (0..n).fold(Qi::zero(), |s, k| s.add(&a[r][k].mul(&b[k][c])))).collect()).collect()
}

fn m_add(a: &MQi, b: &MQi) -> MQi {
    a.iter().zip(b).map(|(x, y)| x.iter().zip(y).map(|(p, q)| p.add(q)).collect()).collect()
}

fn m_sub(a: &MQi, b: &MQi) -> MQi {
    a.iter().zip(b).map(|(x, y)| x.iter().zip(y).map(|(p, q)| p.sub(q)).collect()).collect()
}

fn m_scale(s: &Qi, a: &MQi) -> MQi {
    a.iter().map(|x| x.iter().map(|p| s.mul(p)).collect()).collect()
}

fn m_dag(a: &MQi) -> MQi {
    let n = a.len();
    (0..n).map(|r| (0..n).map(|c| a[c][r].conj()).collect()).collect()
}

// ---- pillar 4 ---------------------------------------------------------------------------------

fn qi_vertex_phases(tree: &[usize], links: &[Qi]) -> Vec<Qi> {
    (0..DIAMOND_VERTICES)
        .map(|v| {
            steps(tree, v).into_iter().fold(Qi::one(), |u, (te, fwd)| if fwd { u.mul(&links[te]) } else { u.mul(&links[te].inv_nz()) })
        })
        .collect()
}

pub fn pillar4() -> Value {
    let trees = spanning_trees();
    let phases = [qi((3, 5), (4, 5)), qi((5, 13), (-12, 13)), qi((0, 1), (1, 1)), qi((8, 17), (15, 17)), qi((4, 5), (-3, 5))];
    let gauge = [Qi::one(), qi((3, 5), (-4, 5)), qi((-5, 13), (12, 13)), qi((15, 17), (8, 17))];
    let gauged: Vec<Qi> = DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| gauge[v].mul(&phases[i]).mul(&gauge[u].inv_nz())).collect();
    let bare = [qi((1, 1), (2, 1)), qi((2, 1), (-1, 1)), qi((3, 2), (1, 2)), qi((-1, 1), (3, 1))];
    let gspin: Vec<Qi> = (0..DIAMOND_VERTICES).map(|v| gauge[v].mul(&bare[v])).collect();
    let bare_dep = bare[3].conj().mul(&bare[1]) != gspin[3].conj().mul(&gspin[1]);
    let mut dressed_inv = true;
    for (tree, _) in &trees {
        let uo = qi_vertex_phases(tree, &phases);
        let ug = qi_vertex_phases(tree, &gauged);
        let d_o: Vec<Qi> = (0..DIAMOND_VERTICES).map(|v| uo[v].inv_nz().mul(&bare[v])).collect();
        let d_g: Vec<Qi> = (0..DIAMOND_VERTICES).map(|v| ug[v].inv_nz().mul(&gspin[v])).collect();
        if d_o[3].conj().mul(&d_o[1]) != d_g[3].conj().mul(&d_g[1]) {
            dressed_inv = false;
        }
    }
    let (z0, o1, mo1, iu, miu) = (Qi::zero(), Qi::one(), qr((-1, 1)), Qi::i_unit(), qi((0, 1), (-1, 1)));
    let g0 = vec![vec![o1.clone(), z0.clone(), z0.clone(), z0.clone()], vec![z0.clone(), o1.clone(), z0.clone(), z0.clone()], vec![z0.clone(), z0.clone(), mo1.clone(), z0.clone()], vec![z0.clone(), z0.clone(), z0.clone(), mo1.clone()]];
    let g1 = vec![vec![z0.clone(), z0.clone(), z0.clone(), o1.clone()], vec![z0.clone(), z0.clone(), o1.clone(), z0.clone()], vec![z0.clone(), mo1.clone(), z0.clone(), z0.clone()], vec![mo1.clone(), z0.clone(), z0.clone(), z0.clone()]];
    let g2 = vec![vec![z0.clone(), z0.clone(), z0.clone(), miu.clone()], vec![z0.clone(), z0.clone(), iu.clone(), z0.clone()], vec![z0.clone(), iu.clone(), z0.clone(), z0.clone()], vec![miu.clone(), z0.clone(), z0.clone(), z0.clone()]];
    let g3 = vec![vec![z0.clone(), z0.clone(), o1.clone(), z0.clone()], vec![z0.clone(), z0.clone(), z0.clone(), mo1.clone()], vec![mo1.clone(), z0.clone(), z0.clone(), z0.clone()], vec![z0.clone(), o1.clone(), z0.clone(), z0.clone()]];
    let gammas = [g0, g1, g2, g3];
    let eta = [1i64, -1, -1, -1];
    let id4 = m_id(4);
    let clifford = (0..4).all(|mu| {
        (0..4).all(|nu| {
            let s = if mu == nu { qr((2 * eta[mu], 1)) } else { z0.clone() };
            m_add(&m_mul(&gammas[mu], &gammas[nu]), &m_mul(&gammas[nu], &gammas[mu])) == m_scale(&s, &id4)
        })
    });
    let slash = |v: &[Q; 4]| -> MQi {
        let mut r = m_scale(&Qi::real(v[0].clone()), &gammas[0]);
        for j in 1..4 {
            r = m_sub(&r, &m_scale(&Qi::real(v[j].clone()), &gammas[j]));
        }
        r
    };
    let mass = qi64(2);
    let prop_inv = |v: &[Q; 4]| m_sub(&slash(v), &m_scale(&Qi::real(mass.clone()), &id4));
    let prop = |v: &[Q; 4]| {
        let den = &v[0] * &v[0] - &v[1] * &v[1] - &v[2] * &v[2] - &v[3] * &v[3] - &mass * &mass;
        m_scale(&Qi::real(Q::one() / den), &m_add(&slash(v), &m_scale(&Qi::real(mass.clone()), &id4)))
    };
    let p = [qi64(5), qi64(1), qi64(2), qi64(-1)];
    let qv = [qi64(2), qi64(-1), qi64(1), qi64(3)];
    let pq = [&p[0] + &qv[0], &p[1] + &qv[1], &p[2] + &qv[2], &p[3] + &qv[3]];
    let (sp, spq, spi, spqi, qs_) = (prop(&p), prop(&pq), prop_inv(&p), prop_inv(&pq), slash(&qv));
    let inv_diff = m_sub(&spqi, &spi) == qs_;
    let sandwiched = clifford && m_mul(&sp, &spi) == id4 && m_mul(&spq, &spqi) == id4 && m_mul(&spq, &m_mul(&qs_, &sp)) == m_sub(&sp, &spq);
    obj(vec![
        ("bare_correlator_gauge_dependent", json!(bare_dep)),
        ("dfm_dressed_correlator_gauge_invariant_all_trees", json!(dressed_inv)),
        ("ward_takahashi_inverse_propagator_diff_exact", json!(inv_diff && sandwiched)),
        ("ward_takahashi_sandwiched_propagator_identity_exact", json!(sandwiched)),
        ("z1_over_z2_ratio", qs(&Q::one())),
    ])
}

// ---- pillar 5 ---------------------------------------------------------------------------------

fn apply_u_s(state: &(Qi, Qi), power: usize) -> (Qi, Qi) {
    let (mut s0, mut s1) = state.clone();
    for _ in 0..(power % 4) {
        let n0 = s1.neg();
        s1 = s0;
        s0 = n0;
    }
    (s0, s1)
}

pub fn pillar5() -> Value {
    let psi0 = (qr((3, 5)), qr((4, 5)));
    let order4 = apply_u_s(&psi0, 1) != psi0 && apply_u_s(&psi0, 2) != psi0 && apply_u_s(&psi0, 4) == psi0;
    let history: Vec<(Qi, Qi)> = (0..4).map(|t| apply_u_s(&psi0, t)).collect();
    let recovers = order4 && (0..4).all(|t| apply_u_s(&history[t], (4 - t) % 4) == psi0);
    let u_s = vec![vec![Qi::zero(), qr((-1, 1))], vec![Qi::one(), Qi::zero()]];
    let pow = |p: usize| (0..(p % 4)).fold(m_id(2), |r, _| m_mul(&r, &u_s));
    let z8 = || vec![vec![Qi::zero(); 8]; 8];
    let (mut w, mut sc, mut d, mut dd) = (z8(), z8(), z8(), z8());
    for t in 0..4 {
        let tn = (t + 1) % 4;
        let (ut, uti) = (pow(t), pow((4 - t) % 4));
        for r in 0..2 {
            for c in 0..2 {
                w[2 * tn + r][2 * t + c] = u_s[r][c].clone();
                sc[2 * tn + r][2 * t + c] = if r == c { Qi::one() } else { Qi::zero() };
                d[2 * t + r][2 * t + c] = ut[r][c].clone();
                dd[2 * t + r][2 * t + c] = uti[r][c].clone();
            }
        }
    }
    let intertwines = m_mul(&dd, &m_mul(&w, &d)) == sc;
    obj(vec![
        ("clock_dimension", json!(4)),
        ("system_step_has_exact_order_4", json!(order4)),
        ("dressed_history_recovers_static_system_state", json!(recovers)),
        ("clock_dressing_intertwines_wheeler_dewitt_operator", json!(intertwines)),
    ])
}

// ---- pillar 6 ---------------------------------------------------------------------------------

pub fn pillar6() -> Value {
    let v = qi64(246);
    let phi = (Qi::new(q(3, 5) * &v, q(4, 5) * &v), Qi::zero());
    let u00 = Qi::new(&phi.1.re / &v, -&phi.1.im / &v);
    let u01 = Qi::new(&phi.0.re / &v, &phi.0.im / &v);
    let u10 = Qi::new(-&phi.0.re / &v, &phi.0.im / &v);
    let u11 = Qi::new(&phi.1.re / &v, &phi.1.im / &v);
    let dressed = (u00.conj().mul(&phi.0).add(&u10.conj().mul(&phi.1)), u01.conj().mul(&phi.0).add(&u11.conj().mul(&phi.1)));
    let q_em = (dressed.0.clone(), Qi::zero());
    let unitary = dressed == (Qi::zero(), Qi::real(v.clone())) && q_em == (Qi::zero(), Qi::zero());
    let (g, gp) = (q(3, 5), q(4, 5));
    let gs = &g * &g + &gp * &gp;
    let sin2 = (&gp * &gp) / &gs;
    let cos2 = (&g * &g) / &gs;
    let mw = (&g * &g * &v * &v) / qi64(4);
    let mz = (&gs * &v * &v) / qi64(4);
    let rho = &mw / (&mz * &cos2);
    let su2 = |nc: i64| qi64(nc) * q(1, 6) + q(-1, 2);
    let cube = |x: Q| &x * &x * &x;
    let cubic = |nc: i64| qi64(nc) * (qi64(2) * cube(q(1, 6)) - cube(q(2, 3)) - cube(q(-1, 3))) + qi64(2) * cube(q(-1, 2)) - cube(q(-1, 1));
    obj(vec![
        ("dressed_higgs_unitary_gauge_exact", json!(unitary)),
        ("sin2_theta_w", qs(&sin2)),
        ("cos2_theta_w", qs(&cos2)),
        ("custodial_rho_ew", qs(&rho)),
        ("su2_sq_u1_anomaly_nc3", qs(&su2(3))),
        ("cubic_hypercharge_anomaly_nc3", qs(&cubic(3))),
        ("cubic_hypercharge_anomaly_nc2", qs(&cubic(2))),
    ])
}

// ---- pillar 7 ---------------------------------------------------------------------------------

fn plaquette(m: &MQi, a: usize, b: usize, j: usize, k: usize) -> Q {
    m[a][j].mul(&m[b][k]).mul(&m[a][k].conj()).mul(&m[b][j].conj()).im
}

pub fn pillar7() -> Value {
    let (c1, s1, c2, s2, c3, s3) = (q(3, 5), q(4, 5), q(3, 5), q(4, 5), q(3, 5), q(4, 5));
    let v = vec![
        vec![Qi::real(&c1 * &c2), Qi::real(&s1 * &c2), Qi::new(Q::zero(), -s2.clone())],
        vec![Qi::new(-&s1 * &c3, -&c1 * &s2 * &s3), Qi::new(&c1 * &c3, -&s1 * &s2 * &s3), Qi::real(&c2 * &s3)],
        vec![Qi::new(&s1 * &s3, -&c1 * &s2 * &c3), Qi::new(-&c1 * &s3, -&s1 * &s2 * &c3), Qi::real(&c2 * &c3)],
    ];
    let pu = [qi((3, 5), (4, 5)), qi((5, 13), (-12, 13)), qi((8, 17), (15, 17))];
    let pd = [qi((4, 5), (-3, 5)), qi((12, 13), (5, 13)), qi((15, 17), (-8, 17))];
    let vr: MQi = (0..3).map(|a| (0..3).map(|j| pu[a].mul(&v[a][j]).mul(&pd[j].conj())).collect()).collect();
    let j_cp = plaquette(&v, 0, 1, 0, 1);
    let pairs = [(0, 1), (1, 2), (2, 0)];
    let all_nine = pairs.iter().all(|&(a, b)| pairs.iter().all(|&(j, k)| {
        let x = plaquette(&v, a, b, j, k);
        x == plaquette(&vr, a, b, j, k) && x == j_cp
    }));
    obj(vec![
        ("ng2_removed_tree_phases", json!(3)),
        ("ng2_physical_cp_phases", json!(0)),
        ("ng3_removed_tree_phases", json!(5)),
        ("ng3_physical_cp_phases", json!(1)),
        ("two_gen_jarlskog_invariant", qs(&Q::zero())),
        ("three_gen_jarlskog_invariant", qs(&j_cp)),
        ("all_nine_jarlskog_quartets_rephasing_invariant", json!(all_nine)),
    ])
}

// ---- pillar 8 ---------------------------------------------------------------------------------

fn det3(a: &MQi) -> Qi {
    let t0 = a[0][0].mul(&a[1][1].mul(&a[2][2]).sub(&a[1][2].mul(&a[2][1])));
    let t1 = a[0][1].mul(&a[1][0].mul(&a[2][2]).sub(&a[1][2].mul(&a[2][0])));
    let t2 = a[0][2].mul(&a[1][0].mul(&a[2][1]).sub(&a[1][1].mul(&a[2][0])));
    t0.sub(&t1).add(&t2)
}

fn su3_b12(a: Qi, b: Qi) -> MQi {
    vec![vec![a.clone(), b.clone(), Qi::zero()], vec![b.conj().neg(), a.conj(), Qi::zero()], vec![Qi::zero(), Qi::zero(), Qi::one()]]
}

fn su3_b23(a: Qi, b: Qi) -> MQi {
    vec![vec![Qi::one(), Qi::zero(), Qi::zero()], vec![Qi::zero(), a.clone(), b.clone()], vec![Qi::zero(), b.conj().neg(), a.conj()]]
}

fn tree_dress_su3(tree: &[usize], links: &[MQi]) -> Vec<MQi> {
    let uv: Vec<MQi> = (0..DIAMOND_VERTICES)
        .map(|v| steps(tree, v).into_iter().fold(m_id(3), |h, (te, fwd)| if fwd { m_mul(&links[te], &h) } else { m_mul(&m_dag(&links[te]), &h) }))
        .collect();
    DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| m_mul(&m_dag(&uv[v]), &m_mul(&links[i], &uv[u]))).collect()
}

fn trace(a: &MQi) -> Qi {
    (0..a.len()).fold(Qi::zero(), |s, i| s.add(&a[i][i]))
}

pub fn pillar8() -> Value {
    let id3 = m_id(3);
    let trees = spanning_trees();
    let links = vec![
        su3_b12(qr((3, 5)), qi((0, 1), (4, 5))),
        su3_b23(qr((4, 5)), qr((3, 5))),
        su3_b12(qr((5, 13)), qr((12, 13))),
        su3_b23(qr((12, 13)), qi((0, 1), (5, 13))),
        m_mul(&su3_b12(qr((4, 5)), qi((0, 1), (3, 5))), &su3_b23(qr((3, 5)), qr((4, 5)))),
    ];
    let in_su3 = links.iter().all(|m| m_mul(&m_dag(m), m) == id3 && det3(m) == Qi::one());
    let non_abelian = m_mul(&links[0], &links[1]) != m_mul(&links[1], &links[0]);
    let gv = [
        id3.clone(),
        su3_b12(qr((4, 5)), qr((3, 5))),
        su3_b23(qr((5, 13)), qi((0, 1), (12, 13))),
        m_mul(&su3_b23(qr((3, 5)), qi((0, 1), (4, 5))), &su3_b12(qr((12, 13)), qr((5, 13)))),
    ];
    let gauged: Vec<MQi> = DIAMOND_EDGES.iter().enumerate().map(|(i, &(u, v))| m_mul(&gv[v], &m_mul(&links[i], &m_dag(&gv[u])))).collect();
    let (mut neutralize, mut gauge_inv) = (true, true);
    for (tree, _) in &trees {
        let d_o = tree_dress_su3(tree, &links);
        let d_g = tree_dress_su3(tree, &gauged);
        if tree.iter().any(|&te| d_o[te] != id3 || d_g[te] != id3) {
            neutralize = false;
        }
        if d_o != d_g {
            gauge_inv = false;
        }
    }
    let diag3 = |d: [i64; 3]| -> MQi {
        let mut m = vec![vec![Qi::zero(); 3]; 3];
        for i in 0..3 {
            m[i][i] = qr((d[i], 1));
        }
        m
    };
    let k4 = [diag3([1, 1, 1]), diag3([1, -1, -1]), diag3([-1, 1, -1]), diag3([-1, -1, 1])];
    let h23 = vec![vec![Qi::zero(), Qi::zero(), Qi::zero()], vec![Qi::zero(), Qi::zero(), Qi::one()], vec![Qi::zero(), Qi::one(), Qi::zero()]];
    let h23_sq = m_mul(&h23, &h23);
    let h23_traceless = trace(&h23) == Qi::zero();
    let vacuum: Vec<MQi> = (0..M).map(|_| id3.clone()).collect();
    let tree0 = &trees[0].0;
    let (mut count, mut nontrivial, mut landau, mut flip, mut collapse) = (0usize, 0usize, true, false, true);
    for i1 in 0..4 {
        for i2 in 0..4 {
            for i3 in 0..4 {
                let g = [&k4[0], &k4[i1], &k4[i2], &k4[i3]];
                let u_copy: Vec<MQi> = DIAMOND_EDGES.iter().map(|&(u, v)| m_mul(g[v], &m_dag(g[u]))).collect();
                count += 1;
                if (i1, i2, i3) != (0, 0, 0) {
                    nontrivial += 1;
                }
                for link in &u_copy {
                    if *link != m_dag(link) {
                        landau = false;
                    }
                    let tr_re = trace(link).re;
                    let fp = trace(&m_mul(link, &h23_sq)).re;
                    if h23_traceless && tr_re == qi64(-1) && fp == qi64(-2) {
                        flip = true;
                    }
                }
                if tree_dress_su3(tree0, &u_copy) != vacuum {
                    collapse = false;
                }
            }
        }
    }
    obj(vec![
        ("su3_edge_links_unitary_det_one", json!(in_su3)),
        ("su3_connection_non_abelian", json!(non_abelian)),
        ("dfm_all_eight_trees_neutralize_tree_edges", json!(neutralize)),
        ("dfm_dressed_cotree_holonomies_gauge_invariant", json!(gauge_inv)),
        ("anchored_landau_gribov_copy_count", json!(count)),
        ("nontrivial_landau_gribov_copy_count", json!(nontrivial)),
        ("all_gribov_copies_satisfy_discrete_landau_divergence_zero", json!(landau)),
        ("gribov_horizon_hessian_flips_sign_to_negative", json!(flip)),
        ("dfm_collapses_all_64_gribov_copies_to_single_dressed_state", json!(collapse)),
    ])
}

// ---- pillar 9: 4x4 rational matrices -----------------------------------------------------------

type M4 = Vec<Vec<Q>>;

fn m4_id() -> M4 {
    (0..4).map(|r| (0..4).map(|c| if r == c { Q::one() } else { Q::zero() }).collect()).collect()
}

fn m4_t(a: &M4) -> M4 {
    (0..4).map(|r| (0..4).map(|c| a[c][r].clone()).collect()).collect()
}

fn m4_mul(a: &M4, b: &M4) -> M4 {
    (0..4).map(|r| (0..4).map(|c| (0..4).map(|k| &a[r][k] * &b[k][c]).sum()).collect()).collect()
}

/// Gauss-Jordan inverse; `None` if singular.
pub fn m4_inv(a: &M4) -> Option<M4> {
    let n = 4;
    let mut aug: Vec<Vec<Q>> = (0..n).map(|r| a[r].iter().cloned().chain((0..n).map(|c| if r == c { Q::one() } else { Q::zero() })).collect()).collect();
    for col in 0..n {
        let piv = (col..n).find(|&r| !aug[r][col].is_zero())?;
        aug.swap(col, piv);
        let s = aug[col][col].clone();
        aug[col] = aug[col].iter().map(|x| x / &s).collect();
        for r in 0..n {
            if r != col && !aug[r][col].is_zero() {
                let f = aug[r][col].clone();
                let pivot_row = aug[col].clone();
                aug[r] = aug[r].iter().zip(&pivot_row).map(|(x, p)| x - &f * p).collect();
            }
        }
    }
    Some(aug.into_iter().map(|row| row[n..].to_vec()).collect())
}

fn inv4(a: &M4) -> M4 {
    m4_inv(a).expect("fixed Lorentz and tetrad fixtures are invertible")
}

fn boost_x(beta: Q) -> M4 {
    let den = Q::one() - &beta * &beta;
    let ch = (Q::one() + &beta * &beta) / &den;
    let sh = (qi64(2) * &beta) / &den;
    let mut m = m4_id();
    m[0][0] = ch.clone();
    m[0][1] = sh.clone();
    m[1][0] = sh;
    m[1][1] = ch;
    m
}

fn rot_yz(c: Q, s: Q) -> M4 {
    let mut m = m4_id();
    m[2][2] = c.clone();
    m[2][3] = -s.clone();
    m[3][2] = s;
    m[3][3] = c;
    m
}

fn tr4(a: &M4) -> Q {
    (0..4).map(|i| a[i][i].clone()).sum()
}

pub fn pillar9() -> Value {
    let id4 = m4_id();
    let mut eta = m4_id();
    for i in 1..4 {
        eta[i][i] = qi64(-1);
    }
    let (b1, b2_) = (q(1, 3), q(1, 2));
    let b_add = (&b1 + &b2_) / (Q::one() + &b1 * &b2_);
    let (lam1, lam2, lam_add) = (boost_x(b1.clone()), boost_x(b2_.clone()), boost_x(b_add));
    let preserves = m4_mul(&m4_t(&lam1), &m4_mul(&eta, &lam1)) == eta;
    let group_law = m4_mul(&lam1, &lam2) == lam_add;
    let mut e0 = m4_id();
    e0[0][0] = qi64(2);
    e0[0][1] = q(1, 2);
    e0[1][1] = q(3, 2);
    e0[2][3] = q(1, 3);
    let mut e1 = m4_id();
    e1[0][0] = q(3, 2);
    e1[1][0] = q(1, 3);
    e1[1][1] = qi64(2);
    e1[3][2] = q(-1, 2);
    let l0 = m4_mul(&lam1, &rot_yz(q(3, 5), q(4, 5)));
    let l1 = m4_mul(&boost_x(q(-2, 5)), &rot_yz(q(5, 13), q(12, 13)));
    let (e0g, e1g) = (m4_mul(&l0, &e0), m4_mul(&l1, &e1));
    let metric = |e: &M4| m4_mul(&m4_t(e), &m4_mul(&eta, e));
    let (g0, g0g, g1, g1g) = (metric(&e0), metric(&e0g), metric(&e1), metric(&e1g));
    let metric_inv = g0 == g0g && g1 == g1g;
    let om = boost_x(q(1, 2));
    let om_g = m4_mul(&l0, &m4_mul(&om, &inv4(&l1)));
    let gam = m4_mul(&inv4(&e0), &m4_mul(&om, &e1));
    let gam_g = m4_mul(&inv4(&e0g), &m4_mul(&om_g, &e1g));
    let conn_inv = gam == gam_g;
    let compatible = m4_mul(&m4_t(&gam), &m4_mul(&g0, &gam)) == g1;
    let l2 = boost_x(q(3, 5));
    let h_art = m4_mul(&m4_mul(&l0, &inv4(&l1)), &m4_mul(&m4_mul(&l1, &inv4(&l2)), &m4_mul(&l2, &inv4(&l0))));
    let h_sub = m4_mul(&boost_x(q(1, 2)), &m4_mul(&boost_x(q(1, 3)), &boost_x(q(-1, 3))));
    let h_sub_d = m4_mul(&inv4(&e0), &m4_mul(&h_sub, &e0));
    let tr_plane = &h_sub[0][0] + &h_sub[1][1];
    let (tr_sub, tr_sub_d) = (tr4(&h_sub), tr4(&h_sub_d));
    let conj = |a: &M4, b: &M4| m4_mul(&inv4(&e0), &m4_mul(&m4_mul(a, &inv4(b)), &e0));
    let (h1, h2, h3) = (conj(&l0, &l1), conj(&l1, &l2), conj(&l2, &l0));
    let bianchi = m4_mul(&h1, &m4_mul(&h2, &h3)) == id4 && h1 != id4;
    obj(vec![
        ("boost_preserves_minkowski_metric", json!(preserves)),
        ("boost_velocity_addition_group_law_holds", json!(group_law)),
        ("induced_spacetime_metric_lorentz_invariant", json!(metric_inv)),
        ("dressed_levi_civita_connection_lorentz_invariant", json!(conn_inv)),
        ("dressed_connection_metric_compatible", json!(compatible)),
        ("artificial_hinge_holonomy_is_identity", json!(h_art == id4)),
        ("substantial_hinge_boost_plane_trace", qs(&tr_plane)),
        ("substantial_hinge_holonomy_trace", qs(&tr_sub)),
        ("substantial_hinge_dressed_trace_matches_spin_trace", json!(tr_sub == tr_sub_d)),
        ("discrete_bianchi_identity_holds_around_3cell", json!(bianchi)),
    ])
}

// ---- dossier ----------------------------------------------------------------------------------

fn t(v: &Value, k: &str) -> bool {
    v[k] == Value::Bool(true)
}

/// Runs all nine pillars and returns the composite report (same keys and order as the retired
/// Python module).
pub fn dossier() -> Value {
    let (p1, p2, p3, p4, p5, p6, p7, p8, p9) = (pillar1(), pillar2(), pillar3(), pillar4(), pillar5(), pillar6(), pillar7(), pillar8(), pillar9());
    let all = t(&p1, "all_tree_edges_neutralized")
        && t(&p1, "dressed_connection_gauge_invariant")
        && t(&p1, "all_tree_changes_unimodular_gl2z")
        && t(&p2, "artificial_all_edges_neutralized")
        && t(&p2, "substantial_tree_edges_neutralized")
        && t(&p2, "two_stage_factorization_matches_full_tree_dressing")
        && t(&p3, "dfm_all_eight_trees_match_f0_and_u")
        && t(&p3, "bphz_uv_boundary_poles_cancel_identically")
        && t(&p4, "dfm_dressed_correlator_gauge_invariant_all_trees")
        && t(&p4, "ward_takahashi_inverse_propagator_diff_exact")
        && t(&p5, "dressed_history_recovers_static_system_state")
        && t(&p5, "clock_dressing_intertwines_wheeler_dewitt_operator")
        && t(&p6, "dressed_higgs_unitary_gauge_exact")
        && p6["custodial_rho_ew"] == "1"
        && p6["cubic_hypercharge_anomaly_nc3"] == "0"
        && t(&p7, "all_nine_jarlskog_quartets_rephasing_invariant")
        && p7["three_gen_jarlskog_invariant"] == "5184/78125"
        && t(&p8, "dfm_collapses_all_64_gribov_copies_to_single_dressed_state")
        && t(&p8, "gribov_horizon_hessian_flips_sign_to_negative")
        && t(&p9, "induced_spacetime_metric_lorentz_invariant")
        && t(&p9, "dressed_levi_civita_connection_lorentz_invariant")
        && t(&p9, "dressed_connection_metric_compatible")
        && t(&p9, "discrete_bianchi_identity_holds_around_3cell");
    obj(vec![
        ("pillar1_abelian_tree_dfm", p1),
        ("pillar2_nonabelian_borel_two_stage_dfm", p2),
        ("pillar3_symanzik_two_forest_and_bphz", p3),
        ("pillar4_dressed_dirac_and_ward_takahashi", p4),
        ("pillar5_page_wootters_clock_dressing", p5),
        ("pillar6_electroweak_doublet_dfm", p6),
        ("pillar7_ckm_jarlskog_bipartite_dfm", p7),
        ("pillar8_su3_spanning_tree_vs_landau_gribov", p8),
        ("pillar9_cartan_regge_lorentz_tetrad_dfm", p9),
        ("all_nine_pillars_pass", json!(all)),
    ])
}

/// The dossier as `serde_json::to_string_pretty` prints it (two-space indent, the layout of
/// Python's `json.dumps(..., indent=2)` for this ASCII-only report).
pub fn dossier_text() -> String {
    serde_json::to_string_pretty(&dossier()).expect("serialisable")
}
