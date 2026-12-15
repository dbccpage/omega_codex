
pub type Op<A> = Box<dyn Fn(A) -> A>;

pub fn op_add<A, F, G>(f: F, g: G) -> impl Fn(A) -> A
where
    A: std::ops::Add<Output = A> + Clone,
    F: Fn(A) -> A,
    G: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x.clone());
        let gx = g(x);
        fx + gx
    }
}

pub fn op_scale<A, F>(alpha: A, f: F) -> impl Fn(A) -> A
where
    A: std::ops::Mul<Output = A> + Clone,
    F: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x);
        alpha.clone() * fx
    }
}

pub fn op_sub<A, F, G>(f: F, g: G) -> impl Fn(A) -> A
where
    A: std::ops::Sub<Output = A> + Clone,
    F: Fn(A) -> A,
    G: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x.clone());
        let gx = g(x);
        fx - gx
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_op_add() {
        let double = |x: f64| 2.0 * x;
        let square = |x: f64| x * x;
        let sum = op_add(double, square);
        assert!((sum(3.0) - 15.0).abs() < 1e-10);
    }

    #[test]
    fn test_op_scale() {
        let square = |x: f64| x * x;
        let scaled = op_scale(3.0, square);
        assert!((scaled(4.0) - 48.0).abs() < 1e-10);
    }

    #[test]
    fn test_op_sub() {
        let f = |x: f64| x * x; // x²
        let g = |x: f64| 2.0 * x; // 2x
        let diff = op_sub(f, g);
        assert!((diff(5.0) - 15.0).abs() < 1e-10);
    }
}
