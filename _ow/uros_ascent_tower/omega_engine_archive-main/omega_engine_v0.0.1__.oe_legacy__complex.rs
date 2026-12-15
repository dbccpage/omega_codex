
pub use crate::ascent::lambdas::l097::sbe::complex::C64;

pub fn euler(theta: f64) -> C64 {
    C64 {
        re: theta.cos(),
        im: theta.sin(),
    }
}

pub fn conj(z: C64) -> C64 {
    C64 {
        re: z.re,
        im: -z.im,
    }
}

pub fn modulus(z: C64) -> f64 {
    (z.re * z.re + z.im * z.im).sqrt()
}

pub fn arg(z: C64) -> f64 {
    z.im.atan2(z.re)
}

pub fn polar(r: f64, theta: f64) -> C64 {
    C64 {
        re: r * theta.cos(),
        im: r * theta.sin(),
    }
}

pub fn exp_c(z: C64) -> C64 {
    let scale = z.re.exp();
    C64 {
        re: scale * z.im.cos(),
        im: scale * z.im.sin(),
    }
}

pub fn ln_c(z: C64) -> C64 {
    C64 {
        re: modulus(z).ln(),
        im: arg(z),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_euler_unit_circle() {
        let z = euler(std::f64::consts::PI / 2.0);
        assert!((z.re - 0.0).abs() < 1e-10); // cos(π/2) = 0
        assert!((z.im - 1.0).abs() < 1e-10); // sin(π/2) = 1
    }

    #[test]
    fn test_euler_identity() {
        let z = euler(std::f64::consts::PI);
        assert!((z.re + 1.0).abs() < 1e-10); // e^{iπ} = -1
        assert!(z.im.abs() < 1e-10);
    }

    #[test]
    fn test_modulus() {
        let z = C64 { re: 3.0, im: 4.0 };
        assert!((modulus(z) - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_polar_roundtrip() {
        let z = polar(2.0, 1.0);
        assert!((modulus(z) - 2.0).abs() < 1e-10);
        assert!((arg(z) - 1.0).abs() < 1e-10);
    }
}
