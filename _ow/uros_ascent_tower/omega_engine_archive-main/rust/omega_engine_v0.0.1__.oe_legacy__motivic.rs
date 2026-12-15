
#[derive(Debug, Clone)]
pub struct HodgeData {
    pub n: usize,
    pub hodge: Vec<Vec<usize>>,
} // hodge[p][q] = h^{p,q}

impl HodgeData {
    pub fn betti(&self, k: usize) -> usize {
        if k >= self.hodge.len() {
            return 0;
        }
        self.hodge[k].iter().sum()
    }
    pub fn euler_char(&self) -> i64 {
        (0..self.hodge.len())
            .map(|k| {
                let b = self.betti(k) as i64;
                if k % 2 == 0 {
                    b
                } else {
                    -b
                }
            })
            .sum()
    }
    pub fn check_hodge_symmetry(&self) -> bool {
        let n = self.hodge.len();
        (0..n).all(|i| {
            (0..self.hodge[i].len()).all(|j| {
                let pq = self.hodge[i].get(j).copied().unwrap_or(0);
                let qp = self
                    .hodge
                    .get(j)
                    .and_then(|r| r.get(i))
                    .copied()
                    .unwrap_or(0);
                pq == qp
            })
        })
    }
}

pub fn tate_conjecture_rank_bound(galois_rank: usize) -> usize {
    galois_rank
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_hodge_p1() {
        let h = HodgeData {
            n: 1,
            hodge: vec![vec![1], vec![0, 1]],
        };
        assert_eq!(h.euler_char(), 2);
    }
}
