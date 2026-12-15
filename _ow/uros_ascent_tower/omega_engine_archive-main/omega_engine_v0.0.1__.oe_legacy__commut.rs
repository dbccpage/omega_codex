
#[derive(Debug, Clone, PartialEq)]
pub struct Poly(pub Vec<i64>);

impl Poly {
    pub fn degree(&self) -> usize {
        self.0.iter().rposition(|&c| c != 0).unwrap_or(0)
    }

    pub fn eval(&self, x: i64) -> i64 {
        self.0
            .iter()
            .enumerate()
            .map(|(i, &c)| c * x.pow(i as u32))
            .sum()
    }

    pub fn add(&self, other: &Self) -> Self {
        let n = self.0.len().max(other.0.len());
        let get = |p: &Self, i: usize| p.0.get(i).copied().unwrap_or(0);
        Poly((0..n).map(|i| get(self, i) + get(other, i)).collect())
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.0.is_empty() || other.0.is_empty() {
            return Poly(vec![]);
        }
        let n = self.0.len() + other.0.len() - 1;
        let mut result = vec![0i64; n];
        for (i, &a) in self.0.iter().enumerate() {
            for (j, &b) in other.0.iter().enumerate() {
                result[i + j] += a * b;
            }
        }
        Poly(result)
    }

    pub fn divmod(&self, div: &Self) -> (Self, Self) {
        let mut rem = self.0.clone();
        let d = div.0.len();
        if rem.len() < d {
            return (Poly(vec![0]), self.clone());
        }
        let lead = *div.0.last().unwrap();
        let mut quot = vec![0i64; rem.len() - d + 1];
        for i in (0..quot.len()).rev() {
            let q = rem[i + d - 1] / lead;
            quot[i] = q;
            for j in 0..d {
                rem[i + j] -= q * div.0[j];
            }
        }
        (Poly(quot), Poly(rem[..d - 1].to_vec()))
    }
}

pub fn poly_gcd(a: &Poly, b: &Poly) -> Poly {
    if b.0.iter().all(|&x| x == 0) {
        return a.clone();
    }
    poly_gcd(b, &a.divmod(b).1)
}

pub fn in_principal_ideal(f: &Poly, g: &Poly) -> bool {
    f.divmod(g).1 .0.iter().all(|&x| x == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poly_mul() {
        let p1 = Poly(vec![1, 1]); // 1 + x
        let p2 = Poly(vec![-1, 1]); // -1 + x
        let prod = p1.mul(&p2);
        assert_eq!(prod.0, vec![-1, 0, 1]); // -1 + 0x + x²
    }

    #[test]
    fn test_poly_gcd() {
        let a = Poly(vec![-1, 0, 1]); // x²-1
        let b = Poly(vec![-1, 1]); // x-1
        let g = poly_gcd(&a, &b);
        assert_eq!(g.0[0].signum(), -1); // normalized to x-1
    }
}
