//! Finite mirror of DER-12703 (`WitnessedDifference.RulerTransport`): step costs on `Z/p`, the
//! plaquette readout, and the class of the transport `T = ψ ∘ φ⁻¹` in the double cosets
//! `Aff(p) \ Sym(p) / Aff(p)`. Integers mod `p` only.

use std::collections::BTreeMap;

/// A permutation of `Z/p` as its table.
pub type Perm = Vec<usize>;

/// Step cost `c[x][u]` mod `p`.
pub type Cost = Vec<Vec<i64>>;

pub fn md(a: i64, p: usize) -> i64 {
    a.rem_euclid(p as i64)
}

/// Inverse of `a` mod a prime `p`.
pub fn inv_mod(a: i64, p: usize) -> Option<i64> {
    let a = md(a, p);
    (1..p as i64).find(|&b| md(a * b, p) == 1)
}

pub fn compose(f: &Perm, g: &Perm) -> Perm {
    g.iter().map(|&x| f[x]).collect()
}

pub fn inverse(f: &Perm) -> Perm {
    let mut out = vec![0; f.len()];
    for (x, &y) in f.iter().enumerate() {
        out[y] = x;
    }
    out
}

/// All permutations of `0..p`, lexicographic.
pub fn all_perms(p: usize) -> Vec<Perm> {
    let mut out = Vec::new();
    let mut cur: Perm = (0..p).collect();
    loop {
        out.push(cur.clone());
        // next permutation
        let Some(i) = (0..p.saturating_sub(1)).rev().find(|&i| cur[i] < cur[i + 1]) else { break };
        let j = (i + 1..p).rev().find(|&j| cur[j] > cur[i]).unwrap();
        cur.swap(i, j);
        cur[i + 1..].reverse();
    }
    out
}

/// The affine maps `x ↦ a x + b`, `a ≠ 0`.
pub fn affine(p: usize) -> Vec<Perm> {
    let mut out = Vec::new();
    for a in 1..p {
        for b in 0..p {
            out.push((0..p).map(|x| (a * x + b) % p).collect());
        }
    }
    out
}

pub fn is_affine(s: &Perm) -> bool {
    affine(s.len()).iter().any(|a| a == s)
}

/// The double-coset class of `t`: its least element in lexicographic order.
pub fn class_of(t: &Perm, aff: &[Perm]) -> Perm {
    let mut best: Option<Perm> = None;
    for a in aff {
        for b in aff {
            let c = compose(a, &compose(t, b));
            if best.as_ref().map_or(true, |x| c < *x) {
                best = Some(c);
            }
        }
    }
    best.unwrap()
}

/// All double cosets, as `class representative → size`.
pub fn double_cosets(p: usize) -> BTreeMap<Perm, usize> {
    let aff = affine(p);
    let mut out = BTreeMap::new();
    for t in all_perms(p) {
        *out.entry(class_of(&t, &aff)).or_insert(0) += 1;
    }
    out
}

/// `plaq c x y u v = c x u − c x v − c y u + c y v` mod `p`.
pub fn plaq(c: &Cost, x: usize, y: usize, u: usize, v: usize, p: usize) -> i64 {
    md(c[x][u] - c[x][v] - c[y][u] + c[y][v], p)
}

/// `c x u = k φ(x) ψ(u) + f(x) + h(u) + e` mod `p`.
pub fn bilinear_cost(k: i64, phi: &Perm, psi: &Perm, f: &[i64], h: &[i64], e: i64) -> Cost {
    let p = phi.len();
    (0..p)
        .map(|x| (0..p).map(|u| md(k * phi[x] as i64 * psi[u] as i64 + f[x] + h[u] + e, p)).collect())
        .collect()
}

/// Relabel the sites by `σ` on both ends: `c'(x, u) = c(σx, σu)`.
pub fn relabel(c: &Cost, sigma: &Perm) -> Cost {
    let p = sigma.len();
    (0..p).map(|x| (0..p).map(|u| c[sigma[x]][sigma[u]]).collect()).collect()
}

/// From the readout alone: if the cost is bilinear up to onsite terms, return `(φ, ψ)` with
/// `φ(0) = ψ(0) = 0` and the scale put into `ψ`, else `None`. The class of `ψ ∘ φ⁻¹` does not
/// depend on these normalisations.
pub fn recover(c: &Cost, p: usize) -> Option<(Perm, Perm)> {
    // Pick a source pair and a target pair with nonzero readout.
    let (x1, u1) = (1..p).flat_map(|x| (1..p).map(move |u| (x, u))).find(|&(x, u)| plaq(c, x, 0, u, 0, p) != 0)?;
    let base = plaq(c, x1, 0, u1, 0, p);
    let ib = inv_mod(base, p)?;
    // φ(x) − φ(0) ∝ plaq(x, 0; u1, 0); ψ(u) − ψ(0) ∝ plaq(x1, 0; u, 0).
    let phi: Vec<i64> = (0..p).map(|x| md(plaq(c, x, 0, u1, 0, p) * ib, p)).collect();
    let psi: Vec<i64> = (0..p).map(|u| plaq(c, x1, 0, u, 0, p)).collect();
    // Check the whole readout is bilinear in these coordinates.
    for x in 0..p {
        for y in 0..p {
            for u in 0..p {
                for v in 0..p {
                    if plaq(c, x, y, u, v, p) != md((phi[x] - phi[y]) * (psi[u] - psi[v]), p) {
                        return None;
                    }
                }
            }
        }
    }
    let to_perm = |w: &[i64]| -> Option<Perm> {
        let mut seen = vec![false; p];
        let mut out = Vec::with_capacity(p);
        for &a in w {
            let a = a as usize;
            if seen[a] {
                return None;
            }
            seen[a] = true;
            out.push(a);
        }
        Some(out)
    };
    Some((to_perm(&phi)?, to_perm(&psi)?))
}

/// The transport `T = ψ ∘ φ⁻¹`.
pub fn transport(phi: &Perm, psi: &Perm) -> Perm {
    compose(psi, &inverse(phi))
}

pub struct Lcg(pub u64);
impl Lcg {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
    pub fn perm(&mut self, p: usize) -> Perm {
        let mut v: Perm = (0..p).collect();
        for i in (1..p).rev() {
            let j = self.below(i + 1);
            v.swap(i, j);
        }
        v
    }
}

/// Dephased mass-keeping tables on `Z/p` (PR #293 §6): first row and column zero, and for
/// every two different sources the difference of their rows takes each residue once.
pub fn dephased_mass_keepers(p: usize) -> Vec<Cost> {
    let rows: Vec<Vec<i64>> = all_perms(p - 1)
        .into_iter()
        .map(|r| std::iter::once(0).chain(r.into_iter().map(|v| v as i64 + 1)).collect())
        .collect();
    let zero = vec![0i64; p];
    let flat = |a: &[i64], b: &[i64]| {
        let mut seen = vec![false; p];
        a.iter().zip(b).all(|(x, y)| {
            let d = md(x - y, p) as usize;
            !std::mem::replace(&mut seen[d], true)
        })
    };
    let mut out = Vec::new();
    let mut cur: Vec<Vec<i64>> = vec![zero.clone()];
    fn go(p: usize, rows: &[Vec<i64>], cur: &mut Vec<Vec<i64>>, out: &mut Vec<Cost>, flat: &dyn Fn(&[i64], &[i64]) -> bool) {
        if cur.len() == p {
            out.push(cur.clone());
            return;
        }
        for r in rows {
            if cur.iter().all(|c| flat(c, r)) {
                cur.push(r.clone());
                go(p, rows, cur, out, flat);
                cur.pop();
            }
        }
    }
    go(p, &rows, &mut cur, &mut out, &flat);
    out
}
