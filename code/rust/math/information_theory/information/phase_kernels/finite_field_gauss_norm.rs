//! Exact finite-field Gauss-sum norm and odd-characteristic complete MUB checks.
//!
//! Mirrors `fm/lean/Math/PhaseKernels/FiniteFieldGaussNorm.lean` (Slice 1 port of GRH's
//! `GaussSumModulusOfLattice.gauss_abs`, checking the Gram identities in `OWE-3003`,
//! discharging `OWE-3127`, and covering
//! the prime-power / linear-character portion of `OWE-3123`).
//!
//! All arithmetic is exact over `𝔽_p[x]/(f(x))` and `ℤ[ζ_p]/(Φ_p)` — zero floats.

use super::ring::{conj, cyclic_mul, cyclotomic, equals_integer};

/// An explicit finite field `GF(p^k) = 𝔽_p[x] / (mod_poly)` of order `q = p^k`.
///
/// Elements are encoded as `0..q` in base-`p` little-endian polynomial coefficients:
/// `e = c_0 + c_1 p + ... + c_{k-1} p^{k-1}` represents `c_0 + c_1 x + ... + c_{k-1} x^{k-1}`.
#[derive(Debug, Clone)]
pub struct ExplicitFinField {
    pub p: usize,
    pub k: usize,
    pub q: usize,
    /// Monic irreducible polynomial over `𝔽_p`, low-to-high coefficients (`len = k + 1`, `last = 1`).
    pub mod_poly: Vec<usize>,
    add_table: Vec<Vec<usize>>,
    neg_table: Vec<usize>,
    mul_table: Vec<Vec<usize>>,
    inv_table: Vec<Option<usize>>,
    trace_table: Vec<usize>,
}

impl ExplicitFinField {
    /// Construct `GF(p^k)` from prime `p` and monic polynomial `mod_poly` of degree `k >= 1`
    /// over `𝔽_p`, verifying every nonzero element has a multiplicative inverse.
    pub fn from_poly(p: usize, mod_poly: &[usize]) -> Result<Self, String> {
        if p < 2 {
            return Err(format!("characteristic p={p} must be >= 2"));
        }
        if mod_poly.len() < 2 {
            return Err("mod_poly must have degree >= 1".to_string());
        }
        let k = mod_poly.len() - 1;
        if mod_poly[k] % p != 1 {
            return Err("mod_poly must be monic mod p".to_string());
        }
        let q = p
            .checked_pow(k as u32)
            .ok_or_else(|| "field order overflow".to_string())?;

        let poly_red: Vec<usize> = mod_poly.iter().map(|&c| c % p).collect();

        let decode = |mut e: usize| -> Vec<usize> {
            let mut c = vec![0usize; k];
            for ci in &mut c {
                *ci = e % p;
                e /= p;
            }
            c
        };
        let encode = |c: &[usize]| -> usize {
            let mut acc = 0usize;
            let mut base = 1usize;
            for &ci in c {
                acc += (ci % p) * base;
                base *= p;
            }
            acc
        };

        let mut add_table = vec![vec![0usize; q]; q];
        let mut neg_table = vec![0usize; q];
        let mut mul_table = vec![vec![0usize; q]; q];

        for a in 0..q {
            let ca = decode(a);
            let neg_c: Vec<usize> = ca.iter().map(|&x| (p - x) % p).collect();
            neg_table[a] = encode(&neg_c);
            for b in 0..q {
                let cb = decode(b);
                let sum_c: Vec<usize> = ca.iter().zip(&cb).map(|(&x, &y)| (x + y) % p).collect();
                add_table[a][b] = encode(&sum_c);

                // Polynomial product mod (p, mod_poly)
                let mut prod = vec![0usize; 2 * k];
                for i in 0..k {
                    for j in 0..k {
                        prod[i + j] = (prod[i + j] + ca[i] * cb[j]) % p;
                    }
                }
                for deg in (k..2 * k).rev() {
                    let lead = prod[deg] % p;
                    if lead != 0 {
                        let shift = deg - k;
                        for j in 0..=k {
                            let sub = (lead * poly_red[j]) % p;
                            prod[shift + j] = (prod[shift + j] + p - sub) % p;
                        }
                    }
                }
                mul_table[a][b] = encode(&prod[..k]);
            }
        }

        // Verify multiplicative inverses exist for all nonzero elements (certifies irreducibility)
        let mut inv_table = vec![None; q];
        for a in 1..q {
            let mut found = None;
            for b in 1..q {
                if mul_table[a][b] == 1 {
                    found = Some(b);
                    break;
                }
            }
            if found.is_none() {
                return Err(format!("polynomial is not irreducible: element {a} has no inverse"));
            }
            inv_table[a] = found;
        }

        // Field trace Tr_{GF(p^k)/GF(p)}(x) = sum_{j=0}^{k-1} x^{p^j} (lies in prime subfield 0..p)
        let pow_elem = |base: usize, mut exp: usize| -> usize {
            let mut res = 1usize;
            let mut cur = base;
            while exp > 0 {
                if exp & 1 == 1 {
                    res = mul_table[res][cur];
                }
                cur = mul_table[cur][cur];
                exp >>= 1;
            }
            res
        };

        let mut trace_table = vec![0usize; q];
        for x in 0..q {
            let mut acc = 0usize;
            let mut p_pow = 1usize;
            for _ in 0..k {
                let term = pow_elem(x, p_pow);
                acc = add_table[acc][term];
                p_pow *= p;
            }
            if acc >= p {
                return Err(format!("trace of {x} did not land in prime subfield: {acc}"));
            }
            trace_table[x] = acc;
        }

        Ok(Self {
            p,
            k,
            q,
            mod_poly: poly_red,
            add_table,
            neg_table,
            mul_table,
            inv_table,
            trace_table,
        })
    }

    pub fn add(&self, a: usize, b: usize) -> usize {
        self.add_table[a][b]
    }

    pub fn neg(&self, a: usize) -> usize {
        self.neg_table[a]
    }

    pub fn sub(&self, a: usize, b: usize) -> usize {
        self.add_table[a][self.neg_table[b]]
    }

    pub fn mul(&self, a: usize, b: usize) -> usize {
        self.mul_table[a][b]
    }

    pub fn inv(&self, a: usize) -> Option<usize> {
        self.inv_table[a]
    }

    pub fn trace(&self, a: usize) -> usize {
        self.trace_table[a]
    }

    /// Standard irreducible polynomials for odd prime and prime-power fields `q ∈ {3,5,7,9,11,13,25,27,49}`
    /// (covering all fields named in `OWE-3127` and `OWE-3004`) plus even-characteristic controls `4, 8`.
    pub fn canonical(q: usize) -> Result<Self, String> {
        match q {
            3 => Self::from_poly(3, &[0, 1]),
            4 => Self::from_poly(2, &[1, 1, 1]),       // x^2 + x + 1 over F_2 (char 2 control)
            5 => Self::from_poly(5, &[0, 1]),
            7 => Self::from_poly(7, &[0, 1]),
            8 => Self::from_poly(2, &[1, 1, 0, 1]),    // x^3 + x + 1 over F_2 (char 2 control)
            9 => Self::from_poly(3, &[1, 0, 1]),       // x^2 + 1 over F_3
            11 => Self::from_poly(11, &[0, 1]),
            13 => Self::from_poly(13, &[0, 1]),
            25 => Self::from_poly(5, &[2, 0, 1]),      // x^2 + 2 over F_5 (2 is non-square mod 5)
            27 => Self::from_poly(3, &[1, 2, 0, 1]),   // x^3 + 2x + 1 over F_3
            49 => Self::from_poly(7, &[1, 0, 1]),      // x^2 + 1 over F_7 (-1 is non-square mod 7)
            _ => Err(format!("no canonical polynomial registered for q={q}")),
        }
    }

    /// Value of the canonical additive character `ψ(t) = ζ_p^{Tr(t)}` as an exponent in `0..p`.
    pub fn psi_exp(&self, t: usize) -> usize {
        self.trace(t)
    }

    /// Linear character sum `∑_{x ∈ F} ψ(c x)` as a count vector in `ℤ[ζ_p]`.
    pub fn linear_char_sum(&self, c: usize) -> Vec<i64> {
        let mut v = vec![0i64; self.p];
        for x in 0..self.q {
            v[self.psi_exp(self.mul(c, x))] += 1;
        }
        v
    }

    /// Quadratic Gauss sum `G(a, b) = ∑_{x ∈ F} ψ(a x^2 + b x)` as a count vector in `ℤ[ζ_p]`.
    pub fn quad_gauss_sum(&self, a: usize, b: usize) -> Vec<i64> {
        let mut v = vec![0i64; self.p];
        for x in 0..self.q {
            let x2 = self.mul(x, x);
            let t = self.add(self.mul(a, x2), self.mul(b, x));
            v[self.psi_exp(t)] += 1;
        }
        v
    }

    /// Exact squared modulus `G(a, b) · conj(G(a, b))` in `ℤ[ζ_p]`.
    pub fn quad_gauss_norm_sq(&self, a: usize, b: usize) -> Vec<i64> {
        let g = self.quad_gauss_sum(a, b);
        cyclic_mul(&g, &conj(&g))
    }

    /// Exact inner product `⟨v_{a,b}, v_{a',b'}⟩ = ∑_x ψ((a - a') x^2 + (b - b') x)` in `ℤ[ζ_p]`.
    pub fn chirp_inner(&self, a: usize, b: usize, a_prime: usize, b_prime: usize) -> Vec<i64> {
        self.quad_gauss_sum(self.sub(a, a_prime), self.sub(b, b_prime))
    }

    /// Exact squared modulus `|⟨v_{a,b}, v_{a',b'}⟩|^2` in `ℤ[ζ_p]`.
    pub fn chirp_inner_norm_sq(
        &self,
        a: usize,
        b: usize,
        a_prime: usize,
        b_prime: usize,
    ) -> Vec<i64> {
        let ip = self.chirp_inner(a, b, a_prime, b_prime);
        cyclic_mul(&ip, &conj(&ip))
    }

    /// Exact inner product `⟨e_y, v_{a,b}⟩ = conj(ψ(a y^2 + b y))` in `ℤ[ζ_p]`.
    pub fn std_chirp_inner(&self, y: usize, a: usize, b: usize) -> Vec<i64> {
        let mut v = vec![0i64; self.p];
        let y2 = self.mul(y, y);
        let t = self.add(self.mul(a, y2), self.mul(b, y));
        let neg_exp = (self.p - self.psi_exp(t)) % self.p;
        v[neg_exp] = 1;
        v
    }

    /// Check all `OWE-3127` / `OWE-3003` identities exhaustively on this field:
    /// - `ψ` nontrivial and unitary (`ψ(t) · conj(ψ(t)) = 1` for every `t`)
    /// - `∑_x ψ(c x) = q [c = 0]` for every `c ∈ F`
    /// - `|G(a, b)|^2 = q` for every `a ≠ 0` and every `b ∈ F`
    /// - within-basis orthogonality (`⟨v_{a,b}, v_{a,b'}⟩ = q [b = b']`)
    /// - cross-basis MUB (`|⟨e_y, v_{a,b}⟩|^2 = 1` and `|⟨v_{a,b}, v_{a',b'}⟩|^2 = q` for `a ≠ a'`).
    pub fn verify_complete_mub_suite(&self) -> Result<(usize, usize), String> {
        let phi = cyclotomic(self.p);
        let qi = self.q as i64;

        // 1. ψ nontrivial and unitary
        let mut saw_nontrivial = false;
        for t in 0..self.q {
            let mut pt = vec![0i64; self.p];
            pt[self.psi_exp(t)] = 1;
            if !equals_integer(&pt, 1, &phi) {
                saw_nontrivial = true;
            }
            let unit_prod = cyclic_mul(&pt, &conj(&pt));
            if !equals_integer(&unit_prod, 1, &phi) {
                return Err(format!("q={}: ψ({t}) not unitary", self.q));
            }
        }
        if !saw_nontrivial {
            return Err(format!("q={}: ψ is trivial", self.q));
        }

        // 2. Linear character sums
        for c in 0..self.q {
            let ls = self.linear_char_sum(c);
            let expected = if c == 0 { qi } else { 0 };
            if !equals_integer(&ls, expected, &phi) {
                return Err(format!("q={}: linear sum failed at c={c}", self.q));
            }
        }

        // 3. Quadratic Gauss sums for every a != 0, b in F
        let mut gauss_cases = 0usize;
        for a in 1..self.q {
            for b in 0..self.q {
                let ns = self.quad_gauss_norm_sq(a, b);
                if !equals_integer(&ns, qi, &phi) {
                    return Err(format!("q={}: |G({a},{b})|^2 != {}", self.q, self.q));
                }
                gauss_cases += 1;
            }
        }

        // 4. Complete q+1 MUB checks (standard vs chirp, within-chirp, and distinct-chirp pairs)
        let mut mub_pairs = 0usize;
        for a in 0..self.q {
            for b in 0..self.q {
                // standard vs chirp
                for y in 0..self.q {
                    let ip = self.std_chirp_inner(y, a, b);
                    let ns = cyclic_mul(&ip, &conj(&ip));
                    if !equals_integer(&ns, 1, &phi) {
                        return Err(format!("q={}: |<e_{y}, v_{a},{b}>|^2 != 1", self.q));
                    }
                    mub_pairs += 1;
                }
                // within same chirp basis
                for b_prime in 0..self.q {
                    let ip = self.chirp_inner(a, b, a, b_prime);
                    let expected = if b == b_prime { qi } else { 0 };
                    if !equals_integer(&ip, expected, &phi) {
                        return Err(format!(
                            "q={}: within-basis <v_{a},{b}, v_{a},{b_prime}> failed",
                            self.q
                        ));
                    }
                }
            }
        }
        // distinct chirp bases: every pair (a, b) vs (a', b') reduces to (a - a', b - b'),
        // already checked across all (c != 0, d) above; also verify direct representative slice
        // exhaustively when q <= 13 and sampled across all distinct (a, a') for larger q.
        if self.q <= 13 {
            for a in 0..self.q {
                for a_prime in 0..self.q {
                    if a == a_prime {
                        continue;
                    }
                    for b in 0..self.q {
                        for b_prime in 0..self.q {
                            let ns = self.chirp_inner_norm_sq(a, b, a_prime, b_prime);
                            if !equals_integer(&ns, qi, &phi) {
                                return Err(format!(
                                    "q={}: |<v_{a},{b}, v_{a_prime},{b_prime}>|^2 != {}",
                                    self.q, self.q
                                ));
                            }
                            mub_pairs += 1;
                        }
                    }
                }
            }
        } else {
            for a in 0..self.q {
                for a_prime in 0..self.q {
                    if a == a_prime {
                        continue;
                    }
                    let ns = self.chirp_inner_norm_sq(a, 1 % self.q, a_prime, 2 % self.q);
                    if !equals_integer(&ns, qi, &phi) {
                        return Err(format!(
                            "q={}: |<v_{a},1, v_{a_prime},2>|^2 != {}",
                            self.q, self.q
                        ));
                    }
                    mub_pairs += 1;
                }
            }
        }

        Ok((gauss_cases, mub_pairs))
    }
}

/// General finite-abelian-group quadratic Gauss sum `∑_{x < n} ζ_n^{a x^2 + b x}` on `ℤ/n`
/// together with its exact radical size `gcd(2 a, n)`.
/// The formula `|G|^2 = n · |rad|` requires the phase to be trivial on the radical.
/// A nontrivial restriction instead gives `|G|^2 = 0`.
///
/// Coefficients are reduced modulo `n` in `i128` before multiplication so extreme `i64`
/// inputs (such as `i64::MAX` or `i64::MIN`) cannot overflow in debug or release builds.
pub fn cyclic_group_gauss_norm_and_radical(n: usize, a: i64, b: i64) -> (Vec<i64>, usize) {
    assert!(n > 0, "group order n must be positive");
    let n128 = n as i128;
    let a_mod = (a as i128).rem_euclid(n128);
    let b_mod = (b as i128).rem_euclid(n128);
    let two_a_mod = (2 * a_mod).rem_euclid(n128);
    let mut g = vec![0i64; n];
    for x in 0..n128 {
        let x2 = (x * x).rem_euclid(n128);
        let idx = (a_mod * x2 + b_mod * x).rem_euclid(n128) as usize;
        g[idx] += 1;
    }
    let ns = cyclic_mul(&g, &conj(&g));
    let mut rad_count = 0usize;
    for w in 0..n128 {
        let step = (two_a_mod * w).rem_euclid(n128);
        if (0..n128).all(|y| (step * y).rem_euclid(n128) == 0) {
            rad_count += 1;
        }
    }
    (ns, rad_count)
}
