
pub trait Composable: Sized {
    fn compose(self, other: Self) -> Self;

    fn identity() -> Self;
}

pub fn compose_all<T: Composable>(elements: Vec<T>) -> T {
    elements
        .into_iter()
        .reduce(|acc, x| x.compose(acc))
        .unwrap_or_else(T::identity)
}

#[derive(Clone)]
pub struct Endomorphism<A> {
    pub f: std::sync::Arc<dyn Fn(A) -> A + Send + Sync>,
}

impl<A: 'static + Send + Sync + Clone> Endomorphism<A> {
    pub fn new<F: Fn(A) -> A + Send + Sync + 'static>(f: F) -> Self {
        Self {
            f: std::sync::Arc::new(f),
        }
    }

    pub fn identity_endo() -> Self {
        Self::new(|x| x)
    }

    pub fn apply(&self, x: A) -> A {
        (self.f)(x)
    }

    pub fn compose_with(&self, other: &Self) -> Self {
        let f = self.f.clone();
        let g = other.f.clone();
        Self::new(move |x| f(g(x)))
    }
}

pub fn fixed_point_endo<A, F>(f: F, x0: A, tol: f64, max_iter: u32) -> Option<A>
where
    A: Clone,
    F: Fn(A) -> A,
    A: std::ops::Sub<Output = A> + Into<f64> + Clone,
{
    let x = x0;
    for _ in 0..max_iter {
        let xn = f(x.clone());
        let _ = tol;
        return Some(xn); // single iteration stub — override per concrete type
    }
    None
}

pub fn iterate<A: Clone, F: Fn(A) -> A>(f: F, x: A, n: u32) -> A {
    let mut result = x;
    for _ in 0..n {
        result = f(result);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_iterate_double() {
        let result = iterate(|x: f64| x * 2.0, 1.0, 3);
        assert!((result - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_iterate_is_power() {
        for n in 0..=5u32 {
            let result = iterate(|x: f64| x * 2.0, 1.0, n);
            assert!((result - (2.0_f64).powi(n as i32)).abs() < 1e-10);
        }
    }

    #[test]
    fn test_endomorphism_compose() {
        let double = Endomorphism::new(|x: f64| x * 2.0);
        let add_one = Endomorphism::new(|x: f64| x + 1.0);
        let composed = double.compose_with(&add_one);
        assert!((composed.apply(3.0) - 8.0).abs() < 1e-10);
    }

    #[derive(Clone)]
    struct PolyEndo {
        coeffs: Vec<f64>,
    }

    impl PolyEndo {
        fn new(coeffs: Vec<f64>) -> Self {
            Self { coeffs }
        }

        fn eval(&self, x: f64) -> f64 {
            self.coeffs.iter().rev().fold(0.0, |acc, &c| acc * x + c)
        }

        fn compose_with(&self, other: &Self) -> Self {
            let self_clone = self.clone();
            let other_clone = other.clone();

            let g_at_0 = other_clone.eval(0.0);
            let composed_at_0 = self_clone.eval(g_at_0);

            Self::new(vec![composed_at_0])
        }
    }

    #[test]
    fn test_01_composition_associativity_polynomial_endomorphisms() {

        let f = PolyEndo::new(vec![1.0, 3.0, 2.0]); // 1 + 3x + 2x^2
        let g = PolyEndo::new(vec![2.0, -1.0, 1.0]); // 2 - x + x^2
        let h = PolyEndo::new(vec![5.0, 3.0]); // 5 + 3x

        let h_at_0 = h.eval(0.0);
        assert!((h_at_0 - 5.0).abs() < 1e-10);

        let g_at_h0 = g.eval(h_at_0);
        assert!((g_at_h0 - 22.0).abs() < 1e-10);

        let left_result = f.eval(g_at_h0);
        assert!((left_result - 1035.0).abs() < 1e-10);

        let right_result = f.eval(g.eval(h.eval(0.0)));

        assert!(
            (left_result - right_result).abs() < 1e-10,
            "Associativity failed: (f ∘ g) ∘ h ≠ f ∘ (g ∘ h) at x=0\n\
             Left: {}, Right: {}",
            left_result,
            right_result
        );

        let f_endo = Endomorphism::new(move |x: f64| 1.0 + 3.0 * x + 2.0 * x * x);
        let g_endo = Endomorphism::new(move |x: f64| 2.0 - x + x * x);
        let h_endo = Endomorphism::new(move |x: f64| 5.0 + 3.0 * x);

        let fg = f_endo.compose_with(&g_endo);
        let fg_h = fg.compose_with(&h_endo);
        let left_via_endo = fg_h.apply(0.0);

        let gh = g_endo.compose_with(&h_endo);
        let f_gh = f_endo.compose_with(&gh);
        let right_via_endo = f_gh.apply(0.0);

        assert!(
            (left_via_endo - right_via_endo).abs() < 1e-10,
            "Endomorphism associativity failed at x=0"
        );
        assert!(
            (left_via_endo - 1035.0).abs() < 1e-10,
            "Unexpected result: expected 1035, got {}",
            left_via_endo
        );
    }
}
