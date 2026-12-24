//! Exact replays for the paper "The fermion sign on finite graphs".
//!
//! A standalone Rust program with no dependencies. Every number is an exact
//! integer: rational inputs are cleared by a known positive scale before any
//! product is taken, so the sign of a scaled quantity is the sign of the
//! rational one. Build and run from the repository root:
//!
//!     rustc --edition 2021 -O atlas/archive/fermion_sign_on_finite_graphs/code/sign_controls.rs -o sign_controls
//!     ./sign_controls
//!
//! The program prints one line per check and exits non-zero on the first
//! failure. It checks fixed finite instances only; no statement about other
//! sizes follows from it.

use std::cmp::Ordering;
use std::collections::VecDeque;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

// ---------------------------------------------------------------------------
// A minimal signed big integer (base 2^32 limbs): add, sub, mul, compare.
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Big {
    neg: bool,
    mag: Vec<u32>, // little endian, no trailing zeros; zero is empty
}

impl Big {
    fn zero() -> Big {
        Big { neg: false, mag: vec![] }
    }
    fn from_i64(v: i64) -> Big {
        let neg = v < 0;
        let mut u = v.unsigned_abs();
        let mut mag = vec![];
        while u > 0 {
            mag.push(u as u32);
            u >>= 32;
        }
        Big { neg, mag }
    }
    fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    fn signum(&self) -> i32 {
        if self.is_zero() {
            0
        } else if self.neg {
            -1
        } else {
            1
        }
    }
    fn trim(mut mag: Vec<u32>) -> Vec<u32> {
        while mag.last() == Some(&0) {
            mag.pop();
        }
        mag
    }
    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }
    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
        let mut carry = 0u64;
        for i in 0..a.len().max(b.len()) {
            let s = carry + *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64;
            out.push(s as u32);
            carry = s >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        // requires |a| >= |b|
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for i in 0..a.len() {
            let mut d = a[i] as i64 - borrow - *b.get(i).unwrap_or(&0) as i64;
            if d < 0 {
                d += 1 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        Big::trim(out)
    }
    fn signed(neg: bool, mag: Vec<u32>) -> Big {
        let mag = Big::trim(mag);
        Big { neg: neg && !mag.is_empty(), mag }
    }
    fn pow(base: i64, e: u32) -> Big {
        let mut r = Big::from_i64(1);
        for _ in 0..e {
            r = &r * &Big::from_i64(base);
        }
        r
    }
    fn divmod_small(mag: &[u32], d: u32) -> (Vec<u32>, u32) {
        let mut out = vec![0u32; mag.len()];
        let mut rem = 0u64;
        for i in (0..mag.len()).rev() {
            let cur = (rem << 32) | mag[i] as u64;
            out[i] = (cur / d as u64) as u32;
            rem = cur % d as u64;
        }
        (Big::trim(out), rem as u32)
    }
}

impl<'a> Add<&'a Big> for &'a Big {
    type Output = Big;
    fn add(self, o: &Big) -> Big {
        if self.neg == o.neg {
            Big::signed(self.neg, Big::add_mag(&self.mag, &o.mag))
        } else if Big::cmp_mag(&self.mag, &o.mag) != Ordering::Less {
            Big::signed(self.neg, Big::sub_mag(&self.mag, &o.mag))
        } else {
            Big::signed(o.neg, Big::sub_mag(&o.mag, &self.mag))
        }
    }
}
impl<'a> Neg for &'a Big {
    type Output = Big;
    fn neg(self) -> Big {
        Big::signed(!self.neg, self.mag.clone())
    }
}
impl<'a> Sub<&'a Big> for &'a Big {
    type Output = Big;
    fn sub(self, o: &Big) -> Big {
        self + &(-o)
    }
}
impl<'a> Mul<&'a Big> for &'a Big {
    type Output = Big;
    fn mul(self, o: &Big) -> Big {
        if self.is_zero() || o.is_zero() {
            return Big::zero();
        }
        let mut out = vec![0u64; self.mag.len() + o.mag.len() + 1];
        for (i, &a) in self.mag.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in o.mag.iter().enumerate() {
                let cur = out[i + j] + a as u64 * b as u64 + carry;
                out[i + j] = cur & 0xffff_ffff;
                carry = cur >> 32;
            }
            let mut k = i + o.mag.len();
            while carry > 0 {
                let cur = out[k] + carry;
                out[k] = cur & 0xffff_ffff;
                carry = cur >> 32;
                k += 1;
            }
        }
        Big::signed(self.neg != o.neg, out.into_iter().map(|x| x as u32).collect())
    }
}
impl fmt::Display for Big {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let mut digits = vec![];
        let mut m = self.mag.clone();
        while !m.is_empty() {
            let (q, r) = Big::divmod_small(&m, 1_000_000_000);
            digits.push(r);
            m = q;
        }
        if self.neg {
            write!(f, "-")?;
        }
        write!(f, "{}", digits.last().unwrap())?;
        for d in digits.iter().rev().skip(1) {
            write!(f, "{:09}", d)?;
        }
        Ok(())
    }
}

type Mat = Vec<Vec<Big>>;

fn identity(n: usize, scale: &Big) -> Mat {
    (0..n)
        .map(|i| (0..n).map(|j| if i == j { scale.clone() } else { Big::zero() }).collect())
        .collect()
}

fn mat_mul(a: &Mat, b: &Mat) -> Mat {
    let n = a.len();
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| (0..n).fold(Big::zero(), |s, k| &s + &(&a[i][k] * &b[k][j])))
                .collect()
        })
        .collect()
}

/// Determinant by the permutation expansion (exact; n <= 6 here).
fn det(m: &Mat) -> Big {
    let n = m.len();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut total = Big::zero();
    permute(m, &mut perm, 0, &mut total);
    total
}

fn permute(m: &Mat, perm: &mut Vec<usize>, k: usize, total: &mut Big) {
    let n = perm.len();
    if k == n {
        let mut inversions = 0;
        for i in 0..n {
            for j in i + 1..n {
                if perm[i] > perm[j] {
                    inversions += 1;
                }
            }
        }
        let mut term = Big::from_i64(if inversions % 2 == 0 { 1 } else { -1 });
        for (i, &p) in perm.iter().enumerate() {
            term = &term * &m[i][p];
            if term.is_zero() {
                return;
            }
        }
        *total = &*total + &term;
        return;
    }
    for i in k..n {
        perm.swap(k, i);
        permute(m, perm, k + 1, total);
        perm.swap(k, i);
    }
}

// ---------------------------------------------------------------------------
// Reporting
// ---------------------------------------------------------------------------

struct Report {
    passed: usize,
}

impl Report {
    fn check(&mut self, name: &str, ok: bool, detail: String) {
        if ok {
            self.passed += 1;
            println!("ok   {name}: {detail}");
        } else {
            println!("FAIL {name}: {detail}");
            std::process::exit(1);
        }
    }
}

/// Jordan-Wigner sign of a hop between modes a and b on an occupation bitmask:
/// (-1) to the number of occupied modes strictly between them.
fn hop_sign(state: u32, a: usize, b: usize) -> i64 {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    let between = (state >> (lo + 1)) & ((1u32 << (hi - lo - 1)) - 1);
    if between.count_ones() % 2 == 1 {
        -1
    } else {
        1
    }
}

// ---------------------------------------------------------------------------
// 1. Meron clusters on the four-site periodic chain (q = 3).
// ---------------------------------------------------------------------------

fn meron(r: &mut Report) {
    let sites = 4usize;
    let times = 4usize; // two repetitions of the even/odd checkerboard
    let node = |t: usize, x: usize| t * sites + x;
    // plaquette: (time, x, y)
    let mut plaq = vec![];
    for t in 0..times {
        let mut x = t % 2;
        while x < sites {
            plaq.push((t, x, (x + 1) % sites));
            x += 2;
        }
    }
    r.check("meron.plaquettes", plaq.len() == 8, format!("{} plaquettes", plaq.len()));
    let n_nodes = sites * times;
    let mut graphs = 0;
    let mut configs = 0i64;
    let mut negative = 0i64;
    let mut meron_graphs = 0;
    let mut signed_sum = 0i64;
    let mut character_failures = 0;
    let mut cancelling_configs = 0i64;
    let mut cancelling_negative = 0i64;
    for gid in 0u32..(1 << plaq.len()) {
        graphs += 1;
        // union-find over space-time nodes
        let mut parent: Vec<usize> = (0..n_nodes).collect();
        fn find(p: &mut Vec<usize>, x: usize) -> usize {
            let mut x = x;
            while p[x] != x {
                p[x] = p[p[x]];
                x = p[x];
            }
            x
        }
        let join = |p: &mut Vec<usize>, a: usize, b: usize| {
            let (ra, rb) = (find(p, a), find(p, b));
            if ra != rb {
                p[ra] = rb;
            }
        };
        for (pid, &(t, x, y)) in plaq.iter().enumerate() {
            let t1 = (t + 1) % times;
            let (a, b, c, d) = (node(t, x), node(t, y), node(t1, x), node(t1, y));
            if (gid >> pid) & 1 == 1 {
                // horizontal breakup: a-b and c-d (weight (q-1)/2 = 1 at q = 3)
                join(&mut parent, a, b);
                join(&mut parent, d, c);
            } else {
                // vertical breakup: a-c and b-d (weight 1)
                join(&mut parent, a, c);
                join(&mut parent, d, b);
            }
        }
        let mut roots: Vec<usize> = (0..n_nodes).map(|v| find(&mut parent, v)).collect();
        let mut labels: Vec<usize> = roots.clone();
        labels.sort();
        labels.dedup();
        for v in roots.iter_mut() {
            *v = labels.binary_search(v).unwrap();
        }
        let k = labels.len();
        let sign_of = |mask: u32| -> i64 {
            // occupation at (t, x): Neel reference (even sites filled) flipped on cluster bits
            let state = |t: usize| -> u32 {
                let mut s = 0u32;
                for x in 0..sites {
                    let bit = ((1 - (x % 2)) as u32 + ((mask >> roots[node(t, x)]) & 1)) % 2;
                    s |= bit << x;
                }
                s
            };
            let mut parity = 0u32;
            for &(t, x, y) in &plaq {
                let (s0, s1) = (state(t), state((t + 1) % times));
                if ((s0 >> x) & 1) != ((s1 >> x) & 1) {
                    let (lo, hi) = if x < y { (x, y) } else { (y, x) };
                    parity += ((s0 >> (lo + 1)) & ((1u32 << (hi - lo - 1)) - 1)).count_ones();
                }
            }
            if parity % 2 == 0 {
                1
            } else {
                -1
            }
        };
        let base = sign_of(0);
        let single: Vec<i64> = (0..k).map(|j| sign_of(1 << j) * base).collect();
        let mut orbit = 0i64;
        let mut orbit_neg = 0i64;
        for mask in 0u32..(1 << k) {
            let s = sign_of(mask);
            let predicted = base * (0..k).filter(|j| (mask >> j) & 1 == 1).map(|j| single[j]).product::<i64>();
            if s != predicted {
                character_failures += 1;
            }
            orbit += s;
            if s < 0 {
                orbit_neg += 1;
            }
            configs += 1;
        }
        negative += orbit_neg;
        signed_sum += orbit;
        let has_meron = single.iter().any(|&s| s == -1);
        if has_meron {
            meron_graphs += 1;
            cancelling_configs += 1 << k;
            cancelling_negative += orbit_neg;
            if orbit != 0 {
                character_failures += 1;
            }
        } else if orbit != (1 << k) * base || base != 1 {
            character_failures += 1;
        }
    }
    r.check("meron.graphs", graphs == 256, format!("{graphs} breakup graphs"));
    r.check("meron.configurations", configs == 1296, format!("{configs} configurations"));
    r.check("meron.negative", negative == 192, format!("{negative} negative configurations"));
    r.check(
        "meron.meron_graphs",
        meron_graphs == 57,
        format!("{meron_graphs} graphs with a meron cluster, {} without", 256 - meron_graphs),
    );
    r.check(
        "meron.cancelling_orbits",
        cancelling_configs == 384 && cancelling_negative == 192,
        format!("meron orbits hold {cancelling_configs} configurations, {cancelling_negative} negative"),
    );
    r.check(
        "meron.character_law",
        character_failures == 0,
        format!("{character_failures} configurations violate sign = product of single-flip signs"),
    );
    r.check("meron.signed_sum", signed_sum == 912, format!("Z = {signed_sum}, Z_abs = {configs}"));

    // Independent occupation-basis transfer trace, no clusters.
    // Two-site factor: diagonal 1 on unmixed pairs, (q+1)/2 = 2 on mixed pairs,
    // hop (q-1)/2 = 1 times the Jordan-Wigner sign.
    let dim = 1usize << sites;
    let mut m = vec![vec![0i64; dim]; dim];
    for i in 0..dim {
        m[i][i] = 1;
    }
    for t in 0..times {
        let mut x = t % 2;
        while x < sites {
            let y = (x + 1) % sites;
            let mut upd = vec![vec![0i64; dim]; dim];
            for state in 0..dim {
                let mixed = ((state >> x) ^ (state >> y)) & 1 == 1;
                let diag = if mixed { 2 } else { 1 };
                for o in 0..dim {
                    upd[state][o] += diag * m[state][o];
                    if mixed {
                        let other = state ^ (1 << x) ^ (1 << y);
                        upd[other][o] += hop_sign(state as u32, x, y) * m[state][o];
                    }
                }
            }
            m = upd;
            x += 2;
        }
    }
    let trace: i64 = (0..dim).map(|i| m[i][i]).sum();
    r.check("meron.transfer_trace", trace == 912, format!("trace = {trace}"));
}

// ---------------------------------------------------------------------------
// 2. Diagonal sign gauges in the occupation basis (Hubbard, t = 1, U = 4).
// ---------------------------------------------------------------------------

/// Returns None if a diagonal +-1 gauge makes every off-diagonal entry
/// nonpositive, or Some(cycle length) of a shortest obstruction cycle.
fn gauge_obstruction(sites: usize, bonds: &[(usize, usize)], n_up: u32, n_down: u32) -> (usize, Option<usize>) {
    let mut states = vec![];
    for up in 0u32..(1 << sites) {
        if up.count_ones() != n_up {
            continue;
        }
        for down in 0u32..(1 << sites) {
            if down.count_ones() == n_down {
                states.push(up | (down << sites));
            }
        }
    }
    let index = |s: u32| states.iter().position(|&x| x == s).unwrap();
    // edge parity 1 when the entry -t*sign is positive (the bad sign)
    let mut adj: Vec<Vec<(usize, u8)>> = vec![vec![]; states.len()];
    for (i, &s) in states.iter().enumerate() {
        for &(x, y) in bonds {
            for spin in 0..2 {
                let (a, b) = (x + spin * sites, y + spin * sites);
                if ((s >> a) ^ (s >> b)) & 1 == 1 {
                    let t = s ^ (1 << a) ^ (1 << b);
                    let value = -hop_sign(s, a, b);
                    adj[i].push((index(t), if value > 0 { 1 } else { 0 }));
                }
            }
        }
    }
    // breadth-first search on the signed double cover from every start
    let mut best: Option<usize> = None;
    for start in 0..states.len() {
        let mut dist = vec![[usize::MAX; 2]; states.len()];
        dist[start][0] = 0;
        let mut q = VecDeque::new();
        q.push_back((start, 0u8));
        while let Some((v, p)) = q.pop_front() {
            for &(w, e) in &adj[v] {
                let np = p ^ e;
                if dist[w][np as usize] == usize::MAX {
                    dist[w][np as usize] = dist[v][p as usize] + 1;
                    q.push_back((w, np));
                }
            }
        }
        if dist[start][1] != usize::MAX {
            best = Some(best.map_or(dist[start][1], |b: usize| b.min(dist[start][1])));
        }
    }
    (states.len(), best)
}

fn gauges(r: &mut Report) {
    let ring = [(0, 1), (1, 2), (2, 3), (0, 3)];
    let (n, ob) = gauge_obstruction(4, &ring[..3], 2, 1);
    r.check("gauge.open_chain", ob.is_none(), format!("4-site open chain, 2 up + 1 down, {n} states: gauge exists"));
    let (n, ob) = gauge_obstruction(4, &ring, 2, 1);
    r.check("gauge.ring", ob.is_some(), format!("4-site ring, 2 up + 1 down, {n} states: odd cycle of length {:?}", ob));
    let (n, ob) = gauge_obstruction(4, &ring, 2, 2);
    r.check(
        "gauge.half_filled_ring",
        ob.is_some(),
        format!("4-site ring, 2 up + 2 down, {n} states: odd cycle of length {:?}", ob),
    );
    let star = [(0, 1), (0, 2), (0, 3)];
    let (n, ob) = gauge_obstruction(4, &star, 2, 1);
    r.check(
        "gauge.star_tree",
        ob.is_some(),
        format!("3-leaf star (a tree), 2 up + 1 down, {n} states: odd cycle of length {:?}", ob),
    );
    let (n, ob) = gauge_obstruction(4, &star, 1, 1);
    r.check("gauge.star_one_per_spin", ob.is_none(), format!("3-leaf star, 1 up + 1 down, {n} states: gauge exists"));
}

// ---------------------------------------------------------------------------
// 3. Auxiliary-field determinants (Suzuki-Trotter, Hirsch decoupling).
// ---------------------------------------------------------------------------

/// Rational number p/q with q > 0, as small integers for inputs.
#[derive(Clone, Copy)]
struct R {
    p: i64,
    q: i64,
}

struct Aux {
    sites: usize,
    slices: usize,
    /// scaled slice factor: B_t = (1/lambda) * Bs_t with integer Bs_t
    lambda: Big,
    t_scaled: Mat,
    hs: R,
    z: R,
    attractive: bool,
}

/// Kinetic matrix: palindromic product of bond factors with entries
/// c = (r + 1/r)/2 on the diagonal pair and s = (r - 1/r)/2 off it.
/// Returned scaled by (2 r_p r_q)^(2 |bonds|) so every entry is an integer.
fn kinetic(sites: usize, bonds: &[(usize, usize)], r: R) -> (Mat, Big, Big) {
    // c = (p^2 + q^2) / (2pq), s = (p^2 - q^2) / (2pq)
    let den = 2 * r.p * r.q;
    let c = r.p * r.p + r.q * r.q;
    let s = r.p * r.p - r.q * r.q;
    let mut order: Vec<(usize, usize)> = bonds.to_vec();
    let mut rev = order.clone();
    rev.reverse();
    order.extend(rev);
    let mut m = identity(sites, &Big::from_i64(1));
    for &(x, y) in &order {
        let mut b = identity(sites, &Big::from_i64(den));
        b[x][x] = Big::from_i64(c);
        b[y][y] = Big::from_i64(c);
        b[x][y] = Big::from_i64(s);
        b[y][x] = Big::from_i64(s);
        m = mat_mul(&b, &m);
    }
    let scale = Big::pow(den, order.len() as u32);
    // det of one bond factor (scaled) is c^2 - s^2 = den^2, so det T = 1 exactly
    let det_scaled = det(&m);
    (m, scale, det_scaled)
}

impl Aux {
    fn new(sites: usize, bonds: &[(usize, usize)], slices: usize, r: R, hs: R, z: R, attractive: bool) -> (Aux, bool) {
        let (t_scaled, t_scale, det_t) = kinetic(sites, bonds, r);
        let det_one = det_t == Big::pow_ref(&t_scale, sites as u32);
        // V = diag(z * hs^(+-1)); scaled by z.q * hs.p * hs.q
        let lambda = &(&t_scale * &Big::from_i64(z.q)) * &Big::from_i64(hs.p * hs.q);
        (Aux { sites, slices, lambda, t_scaled, hs, z, attractive }, det_one)
    }

    /// Scaled propagator P' = lambda^L * P for one spin.
    fn propagator(&self, mask: u32, spin: usize) -> Mat {
        let n = self.sites;
        let mut p = identity(n, &Big::from_i64(1));
        for time in 0..self.slices {
            // V' = z.p * (hs.p^2 or hs.q^2) on the diagonal: z*hs^(+1) scaled by z.q*hs.p*hs.q
            // gives z.p*hs.p^2, z*hs^(-1) gives z.p*hs.q^2.
            let mut v = vec![Big::zero(); n];
            for k in 0..n {
                let bit = (mask >> (time * n + k)) & 1;
                let mut sigma: i64 = if bit == 1 { 1 } else { -1 };
                if !(self.attractive || spin == 0) {
                    sigma = -sigma;
                }
                let h = if sigma > 0 { self.hs.p * self.hs.p } else { self.hs.q * self.hs.q };
                v[k] = Big::from_i64(self.z.p * h);
            }
            let tv: Mat = (0..n)
                .map(|i| (0..n).map(|k| &self.t_scaled[i][k] * &v[k]).collect())
                .collect();
            p = mat_mul(&tv, &p);
        }
        p
    }

    /// Scaled det(I + P): returns D' = lambda^(L n) det(I + P).
    fn scaled_det_i_plus_p(&self, p: &Mat) -> Big {
        let lam_l = Big::pow_ref(&self.lambda, self.slices as u32);
        let mut m = p.clone();
        for i in 0..self.sites {
            m[i][i] = &m[i][i] + &lam_l;
        }
        det(&m)
    }
}

impl Big {
    fn pow_ref(base: &Big, e: u32) -> Big {
        let mut r = Big::from_i64(1);
        for _ in 0..e {
            r = &r * base;
        }
        r
    }
}

fn auxiliary(r: &mut Report) {
    // bonds in sorted order; the Suzuki product runs through them and back
    let ring = [(0, 1), (0, 3), (1, 2), (2, 3)];
    let tri = [(0, 1), (0, 2), (1, 2)];

    // Half-filled bipartite ring, repulsive, z = 1, all 2^8 fields.
    let (a, det_one) = Aux::new(4, &ring, 2, R { p: 3, q: 2 }, R { p: 2, q: 1 }, R { p: 1, q: 1 }, false);
    r.check("aux.kinetic_det_one", det_one, "det T = 1 for the palindromic ring kinetic matrix".into());
    let mut negatives = 0;
    let mut pairing_ok = true;
    let lam_ln = Big::pow_ref(&a.lambda, (a.slices * a.sites) as u32);
    for mask in 0u32..(1 << 8) {
        let pu = a.propagator(mask, 0);
        let pd = a.propagator(mask, 1);
        let du = a.scaled_det_i_plus_p(&pu);
        let dd = a.scaled_det_i_plus_p(&pd);
        if du.signum() * dd.signum() < 0 {
            negatives += 1;
        }
        // d_down = d_up / det P_up  <=>  D'_down * det P'_up = D'_up * lambda^(L n)
        let ep = det(&pu);
        if ep.signum() <= 0 || &dd * &ep != &du * &lam_ln {
            pairing_ok = false;
        }
    }
    r.check(
        "aux.half_filled_pairing",
        pairing_ok,
        "on all 256 fields: det P_up > 0 and d_down = d_up / det P_up".into(),
    );
    r.check("aux.half_filled_nonneg", negatives == 0, format!("{negatives} of 256 fields have d_up d_down < 0"));

    // Attractive triangle (frustrated, not bipartite), z = 3/2, all 2^6 fields.
    let (a, _) = Aux::new(3, &tri, 2, R { p: 3, q: 2 }, R { p: 2, q: 1 }, R { p: 3, q: 2 }, true);
    let mut equal = true;
    for mask in 0u32..(1 << 6) {
        let du = a.scaled_det_i_plus_p(&a.propagator(mask, 0));
        let dd = a.scaled_det_i_plus_p(&a.propagator(mask, 1));
        if du != dd {
            equal = false;
        }
    }
    r.check(
        "aux.attractive_equal_spins",
        equal,
        "attractive triangle, all 64 fields: d_up = d_down, so the weight is a positive scalar times a square".into(),
    );

    // Doped ring: 4 slices, r = 2, hs = 8, z = 2, field mask 15721.
    let (a, _) = Aux::new(4, &ring, 4, R { p: 2, q: 1 }, R { p: 8, q: 1 }, R { p: 2, q: 1 }, false);
    let du = a.scaled_det_i_plus_p(&a.propagator(15721, 0));
    let dd = a.scaled_det_i_plus_p(&a.propagator(15721, 1));
    r.check(
        "aux.doped_ring_witness",
        du.signum() > 0 && dd.signum() < 0,
        format!("mask 15721: sign d_up = {}, sign d_down = {}", du.signum(), dd.signum()),
    );

    // Frustrated triangle at z = 1: 4 slices, r = 2, hs = 8, field mask 1281.
    let (a, _) = Aux::new(3, &tri, 4, R { p: 2, q: 1 }, R { p: 8, q: 1 }, R { p: 1, q: 1 }, false);
    let du = a.scaled_det_i_plus_p(&a.propagator(1281, 0));
    let dd = a.scaled_det_i_plus_p(&a.propagator(1281, 1));
    r.check(
        "aux.triangle_witness",
        du.signum() * dd.signum() < 0,
        format!("mask 1281: sign d_up = {}, sign d_down = {}", du.signum(), dd.signum()),
    );
}

// ---------------------------------------------------------------------------
// 4. Small exact facts used in the text.
// ---------------------------------------------------------------------------

fn small(r: &mut Report) {
    // Zero signed sum without a weight-preserving pairing: +2, -1, -1.
    let w = [(2i64, 1i64), (1, -1), (1, -1)];
    let sum: i64 = w.iter().map(|(a, s)| a * s).sum();
    let paired = w.iter().any(|&(a, s)| s > 0 && w.iter().any(|&(b, t)| t < 0 && a == b));
    r.check("small.unequal_cancellation", sum == 0 && !paired, "+2 -1 -1 sums to zero with no equal-weight pair".into());

    // Cycle rank |E| - |V| + c for the graphs used here.
    for (name, e, v, c, want) in [("ring", 4, 4, 1, 1), ("open chain", 3, 4, 1, 0), ("star", 3, 4, 1, 0), ("triangle", 3, 3, 1, 1)] {
        let rank = e - v + c;
        r.check("small.cycle_rank", rank == want, format!("{name}: |E|-|V|+c = {rank}, 2^{rank} switching classes"));
    }

    // Sign-estimator sample count: M >= (1 - s^2) / (eps^2 s^2) at s = 19/27, eps = 1/100.
    let (sp, sq) = (19i64, 27i64);
    let (ep, eq) = (1i64, 100i64);
    // (1 - s^2)/(eps^2 s^2) = (sq^2 - sp^2) * eq^2 / (ep^2 * sp^2)
    let num = (sq * sq - sp * sp) * eq * eq;
    let den = ep * ep * sp * sp;
    let m = (num + den - 1) / den;
    r.check("small.sample_bound", m == 10194, format!("<Sign> = 19/27, relative error 1%: at least {m} independent samples"));
}

fn main() {
    let mut r = Report { passed: 0 };
    meron(&mut r);
    gauges(&mut r);
    auxiliary(&mut r);
    small(&mut r);
    println!("all {} checks passed", r.passed);
}
