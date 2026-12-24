
pub struct Density<F> {
    pub f: F,
    pub support: (f64, f64),
}

impl<F: Fn(f64) -> f64> Density<F> {
    pub fn new(f: F, a: f64, b: f64) -> Self {
        Self { f, support: (a, b) }
    }
}

pub fn expectation<F, G>(density: &Density<F>, g: G, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    let (a, b) = density.support;

    if a.is_finite() && b.is_finite() {
        let h = (b - a) / n as f64;
        let integrand = |x: f64| g(x) * (density.f)(x);
        let mut sum = 0.5 * (integrand(a) + integrand(b));
        for i in 1..n {
            let x = a + i as f64 * h;
            sum += integrand(x);
        }
        return sum * h;
    }

    if a == 0.0 && b.is_infinite() {
        let h = 1.0 / n as f64;
        let mut sum = 0.0;
        for i in 1..n {
            let t = i as f64 * h;
            let x = t / (1.0 - t);
            let dx_dt = 1.0 / ((1.0 - t) * (1.0 - t));
            sum += g(x) * (density.f)(x) * dx_dt;
        }
        return sum * h;
    }

    let effective_b = if b.is_infinite() { 50.0 } else { b };
    let effective_a = if a.is_infinite() { -50.0 } else { a };
    let h = (effective_b - effective_a) / n as f64;
    let integrand = |x: f64| g(x) * (density.f)(x);
    let mut sum = 0.5 * (integrand(effective_a) + integrand(effective_b));
    for i in 1..n {
        let x = effective_a + i as f64 * h;
        sum += integrand(x);
    }
    sum * h
}

pub fn mean<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    expectation(density, |x| x, n)
}

pub fn second_moment<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    expectation(density, |x| x * x, n)
}

pub fn variance<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    let m1 = mean(density, n);
    let m2 = second_moment(density, n);
    m2 - m1 * m1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_uniform_mean() {
        let d = Density::new(|_x| 1.0, 0.0, 1.0);
        let m = mean(&d, 10000);
        assert!((m - 0.5).abs() < 1e-4, "E[X] = {}", m);
    }

    #[test]
    fn test_triangular_density() {
        let d = Density::new(|x| 2.0 * x, 0.0, 1.0);
        let m = mean(&d, 10000);
        let v = variance(&d, 10000);
        assert!((m - 2.0 / 3.0).abs() < 1e-4, "E[X] = {}", m);
        assert!((v - 1.0 / 18.0).abs() < 1e-3, "Var = {}", v);
    }

    #[test]
    fn test_exponential_mean() {
        let lambda = 2.0;
        let d = Density::new(
            move |x: f64| lambda * (-lambda * x).exp(),
            0.0,
            f64::INFINITY,
        );
        let m = mean(&d, 50000);
        let v = variance(&d, 50000);
        assert!((m - 0.5).abs() < 0.01, "E[X] = {}", m);
        assert!((v - 0.25).abs() < 0.02, "Var = {}", v);
    }
}
