//! The part of CPython's `random.Random` that the ported checks used, reproduced so the
//! seeded instances are the same ones: MT19937 seeded from a non-negative integer by
//! `init_by_array`, `getrandbits(k)` for k <= 32, `_randbelow` (rejection sampling),
//! `randint`, `sample(range(n), k)` in the pool branch, and `random()`.
//!
//! `random()` is returned as its 53-bit numerator r (the float is r / 2^53), so the
//! comparisons `rng.random() < p` are done on integers; no floating point is used.

const N: usize = 624;
const M: usize = 397;

pub struct PyRandom {
    mt: [u32; N],
    index: usize,
}

impl PyRandom {
    /// `random.Random(seed)` for an integer seed 0 <= seed < 2^64.
    pub fn new(seed: u64) -> PyRandom {
        let mut key = vec![seed as u32];
        if seed >> 32 != 0 {
            key.push((seed >> 32) as u32);
        }
        let mut r = PyRandom { mt: [0; N], index: N };
        r.init_genrand(19650218);
        let (mut i, mut j) = (1usize, 0usize);
        for _ in 0..N.max(key.len()) {
            r.mt[i] = (r.mt[i] ^ (r.mt[i - 1] ^ (r.mt[i - 1] >> 30)).wrapping_mul(1664525))
                .wrapping_add(key[j])
                .wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= N {
                r.mt[0] = r.mt[N - 1];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
        }
        for _ in 0..N - 1 {
            r.mt[i] = (r.mt[i] ^ (r.mt[i - 1] ^ (r.mt[i - 1] >> 30)).wrapping_mul(1566083941)).wrapping_sub(i as u32);
            i += 1;
            if i >= N {
                r.mt[0] = r.mt[N - 1];
                i = 1;
            }
        }
        r.mt[0] = 0x8000_0000;
        r
    }

    fn init_genrand(&mut self, s: u32) {
        self.mt[0] = s;
        for i in 1..N {
            self.mt[i] = 1812433253u32.wrapping_mul(self.mt[i - 1] ^ (self.mt[i - 1] >> 30)).wrapping_add(i as u32);
        }
        self.index = N;
    }

    fn genrand_uint32(&mut self) -> u32 {
        if self.index >= N {
            for k in 0..N {
                let y = (self.mt[k] & 0x8000_0000) | (self.mt[(k + 1) % N] & 0x7fff_ffff);
                let mag = if y & 1 == 1 { 0x9908_b0df } else { 0 };
                self.mt[k] = self.mt[(k + M) % N] ^ (y >> 1) ^ mag;
            }
            self.index = 0;
        }
        let mut y = self.mt[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^= y >> 18;
        y
    }

    /// `getrandbits(k)` for 1 <= k <= 32.
    pub fn getrandbits(&mut self, k: u32) -> u32 {
        assert!((1..=32).contains(&k));
        self.genrand_uint32() >> (32 - k)
    }

    /// `_randbelow(n)` for 1 <= n < 2^32.
    pub fn randbelow(&mut self, n: u32) -> u32 {
        assert!(n >= 1);
        let k = 32 - n.leading_zeros();
        loop {
            let r = self.getrandbits(k);
            if r < n {
                return r;
            }
        }
    }

    /// `randint(a, b)`, both ends included.
    pub fn randint(&mut self, a: i64, b: i64) -> i64 {
        a + self.randbelow((b - a + 1) as u32) as i64
    }

    /// The numerator r of `random()` = r / 2^53.
    pub fn random53(&mut self) -> u64 {
        let a = (self.genrand_uint32() >> 5) as u64;
        let b = (self.genrand_uint32() >> 6) as u64;
        a * 67108864 + b
    }

    /// `sample(range(n), k)` for n <= 21 (CPython's pool branch).
    pub fn sample_range(&mut self, n: usize, k: usize) -> Vec<usize> {
        assert!(k <= n && n <= 21);
        let mut pool: Vec<usize> = (0..n).collect();
        let mut out = Vec::with_capacity(k);
        for i in 0..k {
            let j = self.randbelow((n - i) as u32) as usize;
            out.push(pool[j]);
            pool[j] = pool[n - i - 1];
        }
        out
    }
}

/// 2^53 times the double nearest to 0.5, 0.6, 0.7 and 0.8 (each an exact integer), so
/// `random() < p` is `random53() < P`.
pub const P_0_5: u64 = 4503599627370496;
pub const P_0_6: u64 = 5404319552844595;
pub const P_0_7: u64 = 6305039478318694;
pub const P_0_8: u64 = 7205759403792794;

#[cfg(test)]
mod tests {
    use super::*;

    /// Values printed by CPython 3.14 for the same calls.
    #[test]
    fn matches_cpython() {
        let mut r = PyRandom::new(20261027);
        let got: Vec<u64> = (0..3).map(|_| r.random53()).collect();
        assert_eq!(got, CPY_RANDOM53);
        let ints: Vec<i64> = (0..8).map(|_| r.randint(-12, 12)).collect();
        assert_eq!(ints, CPY_RANDINT);
        assert_eq!(r.sample_range(4, 3), CPY_SAMPLE);
    }

    const CPY_RANDOM53: [u64; 3] = [1378145285642592, 7279505651827698, 1717336069691634];
    const CPY_RANDINT: [i64; 8] = [-6, 1, -9, -5, -12, -12, 3, 1];
    const CPY_SAMPLE: [usize; 3] = [3, 2, 0];
}
