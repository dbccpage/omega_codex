
#[derive(Debug, Clone, PartialEq)]
pub enum Coproduct<A, B> {
    Left(A),
    Right(B),
}

impl<A, B> Coproduct<A, B> {
    pub fn is_left(&self) -> bool {
        matches!(self, Coproduct::Left(_))
    }
    pub fn is_right(&self) -> bool {
        matches!(self, Coproduct::Right(_))
    }

    pub fn fold<C>(self, f: impl FnOnce(A) -> C, g: impl FnOnce(B) -> C) -> C {
        match self {
            Coproduct::Left(a) => f(a),
            Coproduct::Right(b) => g(b),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coproduct() {
        let x: Coproduct<i32, &str> = Coproduct::Left(42);
        assert!(x.is_left());
    }

    #[test]
    fn test_coproduct_fold() {
        let x: Coproduct<i32, f64> = Coproduct::Left(42);
        let result = x.fold(|n| n as f64 * 2.0, |f| f);
        assert!((result - 84.0).abs() < 1e-10);
    }
}
