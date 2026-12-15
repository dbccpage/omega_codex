
pub fn golden_section<F: Fn(f64) -> f64>(f: F, mut a: f64, mut b: f64, tol: f64) -> f64 {
    let phi = (5.0_f64.sqrt() - 1.0) / 2.0; // golden ratio conjugate
    let mut c = b - phi * (b - a);
    let mut d = a + phi * (b - a);
    while (b - a) > tol {
        if f(c) < f(d) {
            b = d;
        } else {
            a = c;
        }
        c = b - phi * (b - a);
        d = a + phi * (b - a);
    }
    (a + b) / 2.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_golden_section_parabola_at_origin() {
        let min = golden_section(|x| x * x, -2.0, 2.0, 1e-8);
        assert!(min.abs() < 1e-6, "Expected ~0, got {}", min);
    }

    #[test]
    fn test_golden_section_offset_parabola() {
        let min = golden_section(|x| (x - 3.0).powi(2), 1.0, 5.0, 1e-8);
        assert!((min - 3.0).abs() < 1e-6, "Expected ~3.0, got {}", min);
    }

    #[test]
    fn test_golden_section_respects_tolerance() {
        let tol = 1e-4;
        let min = golden_section(|x| (x - 0.5).powi(2), 0.0, 1.0, tol);
        assert!((min - 0.5).abs() < tol);
    }

    #[test]
    fn test_golden_section_result_in_bracket() {
        let (a, b) = (1.0_f64, 4.0_f64);
        let min = golden_section(|x| (x - 2.5).powi(2), a, b, 1e-6);
        assert!(
            min >= a && min <= b,
            "Result {} outside [{}, {}]",
            min,
            a,
            b
        );
    }
}
