
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KClass {
    pub positive_rank: i32,
    pub negative_rank: i32,
}

impl KClass {
    pub fn trivial(rank: i32) -> Self {
        Self {
            positive_rank: rank,
            negative_rank: 0,
        }
    }
    pub fn add(&self, other: &Self) -> Self {
        Self {
            positive_rank: self.positive_rank + other.positive_rank,
            negative_rank: self.negative_rank + other.negative_rank,
        }
    }
    pub fn neg(&self) -> Self {
        Self {
            positive_rank: self.negative_rank,
            negative_rank: self.positive_rank,
        }
    }
    pub fn virtual_rank(&self) -> i32 {
        self.positive_rank - self.negative_rank
    }
}

pub fn k_sphere2_generators() -> (KClass, KClass) {
    (
        KClass::trivial(1),
        KClass {
            positive_rank: 1,
            negative_rank: 1,
        },
    ) // η - trivial = reduced
}

pub fn bott_period() -> usize {
    2
}

pub fn atiyah_singer_index(analytical_index: i64) -> i64 {
    analytical_index
} // tautology here

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_k_class_add() {
        let e = KClass::trivial(2);
        let f = KClass::trivial(3);
        assert_eq!(e.add(&f).virtual_rank(), 5);
    }
}
