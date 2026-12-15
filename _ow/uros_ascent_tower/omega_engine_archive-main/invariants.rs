#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BettiNumbers {
    pub ranks: Vec<i64>,
}

impl BettiNumbers {
    pub fn new(ranks: Vec<i64>) -> Self {
        Self { ranks }
    }

    pub fn euler_characteristic(&self) -> i64 {
        euler_characteristic(&self.ranks)
    }

    pub fn poincare_polynomial_terms(&self) -> Vec<(usize, i64)> {
        self.ranks
            .iter()
            .enumerate()
            .filter_map(|(degree, rank)| (*rank != 0).then_some((degree, *rank)))
            .collect()
    }
}

pub fn euler_characteristic(betti: &[i64]) -> i64 {
    betti
        .iter()
        .enumerate()
        .map(|(index, value)| if index % 2 == 0 { *value } else { -*value })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn euler_characteristic_exact() {
        assert_eq!(euler_characteristic(&[1, 1, 0]), 0);
        assert_eq!(euler_characteristic(&[1, 0, 1]), 2);
    }

    #[test]
    fn betti_numbers_emit_poincare_terms() {
        let betti = BettiNumbers::new(vec![1, 0, 2]);
        assert_eq!(betti.euler_characteristic(), 3);
        assert_eq!(betti.poincare_polynomial_terms(), vec![(0, 1), (2, 2)]);
    }
}
