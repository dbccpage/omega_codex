
pub trait Equivalence {
    fn equivalent(&self, other: &Self) -> bool;
}

#[derive(Debug, Clone)]
pub struct EquivClass<T> {
    pub representative: T,
}

impl<T: Equivalence + Clone> EquivClass<T> {
    pub fn new(x: T) -> Self {
        Self { representative: x }
    }

    pub fn contains(&self, x: &T) -> bool {
        self.representative.equivalent(x)
    }
}

pub fn quotient<T: Equivalence + Clone>(items: Vec<T>) -> Vec<EquivClass<T>> {
    let mut classes: Vec<EquivClass<T>> = Vec::new();
    for item in items {
        if !classes.iter().any(|c| c.contains(&item)) {
            classes.push(EquivClass::new(item));
        }
    }
    classes
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Z2Parity(pub bool); // true = even, false = odd

impl Equivalence for Z2Parity {
    fn equivalent(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

#[derive(Clone)]
pub struct EpsEquiv(pub f64, pub f64); // (value, epsilon)

impl Equivalence for EpsEquiv {
    fn equivalent(&self, other: &Self) -> bool {
        (self.0 - other.0).abs() < self.1.min(other.1)
    }
}

pub trait GaugeEquivalent {
    type GaugeParam;
    fn gauge_transform(&self, param: &Self::GaugeParam) -> Self;
    fn is_gauge_equivalent(&self, other: &Self, params: &[Self::GaugeParam]) -> bool
    where
        Self: Equivalence + Sized,
    {
        params
            .iter()
            .any(|g| self.gauge_transform(g).equivalent(other))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_z2_quotient() {
        let items: Vec<Z2Parity> = (0..6).map(|i| Z2Parity(i % 2 == 0)).collect();
        let classes = quotient(items);
        assert_eq!(classes.len(), 2); // even class and odd class
    }

    #[test]
    fn test_eps_equivalence() {
        let a = EpsEquiv(1.0, 1e-5);
        let b = EpsEquiv(1.0 + 1e-6, 1e-5);
        assert!(a.equivalent(&b));
        let c = EpsEquiv(2.0, 1e-5);
        assert!(!a.equivalent(&c));
    }
}
