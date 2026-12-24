
pub trait Composable: Sized {
    fn compose(self, other: Self) -> Self;
    fn identity() -> Self;
}

pub fn iterate<A: Clone, F: Fn(A) -> A>(f: F, x: A, n: u32) -> A {
    (0..n).fold(x, |acc, _| f(acc))
}

pub fn chain<T: Composable>(steps: Vec<T>) -> T {
    steps
        .into_iter()
        .reduce(|acc, x| x.compose(acc))
        .unwrap_or_else(T::identity)
}

pub struct Endo<A>(pub Box<dyn Fn(A) -> A>);

impl<A: 'static> Endo<A> {
    pub fn new<F: Fn(A) -> A + 'static>(f: F) -> Self {
        Self(Box::new(f))
    }
    pub fn id() -> Self {
        Self::new(|x| x)
    }
    pub fn apply(&self, x: A) -> A {
        (self.0)(x)
    }
    pub fn then<F: Fn(A) -> A + 'static>(self, g: F) -> Self {
        Self::new(move |x| g(self.apply(x)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_iterate_links_to_l001() {
        for n in 0..6u32 {
            assert!((iterate(|x: f64| x * 2.0, 1.0, n) - 2f64.powi(n as i32)).abs() < 1e-10);
        }
    }

    #[test]
    fn test_endo_then() {
        let f = Endo::new(|x: f64| x + 1.0).then(|x| x * 2.0);
        assert!((f.apply(3.0) - 8.0).abs() < 1e-10);
    }
}
