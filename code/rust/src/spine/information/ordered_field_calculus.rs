//! Exact polynomial examples for the ordered-field epsilon-delta theorems.
//! Finite checks exercise the definitions; Lean proves the quantified limits.
use num_bigint::BigInt;
pub use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};

pub fn rational(n: i64, d: i64) -> Q {
    assert_ne!(d, 0, "zero denominator");
    Q::new(BigInt::from(n), BigInt::from(d))
}
fn power(x: &Q, n: usize) -> Q {
    (0..n).fold(Q::one(), |v, _| v * x)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    ZeroStep,
    NonpositiveEpsilon,
}
/// Ascending coefficients. Empty and trailing-zero lists retain their identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Polynomial(pub Vec<Q>);
impl Polynomial {
    /// Power-sum evaluation, independent of Lean's Horner recursion.
    pub fn value(&self, x: &Q) -> Q {
        let mut xp = Q::one();
        let mut y = Q::zero();
        for c in &self.0 {
            y += c * &xp;
            xp *= x;
        }
        y
    }
    pub fn derivative(&self) -> Self {
        Self(
            self.0
                .iter()
                .enumerate()
                .skip(1)
                .map(|(k, c)| c * Q::from_integer(BigInt::from(k)))
                .collect(),
        )
    }
    pub fn multiply(&self, rhs: &Self) -> Self {
        if self.0.is_empty() || rhs.0.is_empty() {
            return Self(vec![]);
        }
        let mut out = vec![Q::zero(); self.0.len() + rhs.0.len() - 1];
        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in rhs.0.iter().enumerate() {
                out[i + j] += a * b;
            }
        }
        Self(out)
    }
    pub fn forward_difference(&self, x: &Q, h: &Q) -> Result<Q, Refusal> {
        if h.is_zero() {
            return Err(Refusal::ZeroStep);
        }
        Ok((self.value(&(x + h)) - self.value(x)) / h)
    }
    /// Binomial remainder bound: sum |c_k| choose(k,j) |x|^(k-j) |h|^(j-1), j>=2.
    pub fn difference_error_bound(&self, x: &Q, h: &Q) -> Q {
        let mut bound = Q::zero();
        for (k, c) in self.0.iter().enumerate().skip(2) {
            let mut binomial = BigInt::one();
            for j in 0..=k {
                if j >= 2 {
                    bound += c.abs()
                        * Q::from_integer(binomial.clone())
                        * power(&x.abs(), k - j)
                        * power(&h.abs(), j - 1);
                }
                if j < k {
                    binomial = binomial * BigInt::from(k - j) / BigInt::from(j + 1);
                }
            }
        }
        bound
    }
    /// For |h|<delta, each |h|^(j-1)<=|h| since delta<=1.
    /// Rust samples this sufficient radius; the general derivative is proved in Lean.
    pub fn epsilon_radius(&self, x: &Q, epsilon: &Q) -> Result<Q, Refusal> {
        if epsilon <= &Q::zero() {
            return Err(Refusal::NonpositiveEpsilon);
        }
        Ok(Q::one().min(epsilon / (self.difference_error_bound(x, &Q::one()) + Q::one())))
    }
}
pub fn coefficients(mut code: usize, len: usize) -> Polynomial {
    Polynomial(
        (0..len)
            .map(|_| {
                let c = (code % 3) as i64 - 1;
                code /= 3;
                rational(c, 1)
            })
            .collect(),
    )
}
fn qtext(q: &Q) -> String {
    format!("{}/{}", q.numer(), q.denom())
}
/// Ordered records: 40 coefficient lists * 9 points * 4 signed steps, then 81 affine pairs * 9 points.
pub fn comparison_text() -> String {
    let mut lines = Vec::new();
    for len in 0..=3 {
        for code in 0..3usize.pow(len as u32) {
            let p = coefficients(code, len);
            for xi in -4..=4 {
                let x = rational(xi, 4);
                for hi in [-2, -1, 1, 2] {
                    let h = rational(hi, 16);
                    let d = p.derivative().value(&x);
                    let quotient = p.forward_difference(&x, &h).unwrap();
                    lines.push(format!(
                        "P {len} {code} {xi} {hi} {} {} {} {}",
                        qtext(&p.value(&x)),
                        qtext(&d),
                        qtext(&quotient),
                        qtext(&(quotient - d).abs())
                    ));
                }
            }
        }
    }
    for i in 0..9 {
        for j in 0..9 {
            let a = coefficients(i, 2);
            let b = coefficients(j, 2);
            let p = a.multiply(&b);
            for xi in -4..=4 {
                let x = rational(xi, 4);
                lines.push(format!(
                    "M {i} {j} {xi} {} {}",
                    qtext(&p.value(&x)),
                    qtext(&p.derivative().value(&x))
                ));
            }
        }
    }
    assert_eq!(lines.len(), 2169);
    lines.join(
        "
",
    ) + "
"
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn polynomial_remainders_and_radii() {
        let mut samples = 0;
        let mut radius_samples = 0;
        for len in 0..=4 {
            for code in 0..3usize.pow(len as u32) {
                let p = coefficients(code, len);
                for xi in -4..=4 {
                    let x = rational(xi, 4);
                    let d = p.derivative().value(&x);
                    for hi in [-2, -1, 1, 2] {
                        let h = rational(hi, 16);
                        let err = (p.forward_difference(&x, &h).unwrap() - &d).abs();
                        let bound = p.difference_error_bound(&x, &h);
                        assert!(err <= bound);
                        assert!(
                            p.difference_error_bound(&x, &(&h / rational(2, 1)))
                                <= bound / rational(2, 1)
                        );
                        samples += 1;
                    }
                    for eps in [rational(1, 1), rational(1, 8), rational(1, 64)] {
                        let delta = p.epsilon_radius(&x, &eps).unwrap();
                        assert!(delta > rational(0, 1) && delta <= rational(1, 1));
                        for sign in [-1, 1] {
                            for divisor in [2, 4] {
                                let h = &delta * rational(sign, divisor);
                                let err = (p.forward_difference(&x, &h).unwrap() - &d).abs();
                                assert!(err < eps);
                                radius_samples += 1;
                            }
                        }
                    }
                }
            }
        }
        assert_eq!((samples, radius_samples), (4356, 13068));
    }
    #[test]
    fn coefficient_product_rule() {
        let mut values = 0;
        let mut differences = 0;
        let mut wrong = [0, 0, 0];
        for i in 0..27 {
            for j in 0..27 {
                let a = coefficients(i, 3);
                let b = coefficients(j, 3);
                let p = a.multiply(&b);
                for xi in -4..=4 {
                    let x = rational(xi, 4);
                    let av = a.value(&x);
                    let bv = b.value(&x);
                    let da = a.derivative().value(&x);
                    let db = b.derivative().value(&x);
                    let d = p.derivative().value(&x);
                    assert_eq!(p.value(&x), &av * &bv);
                    assert_eq!(d, &da * &bv + &av * &db);
                    for (k, bad) in [&da * &bv - &av * &db, &da * &bv, &da * &db]
                        .into_iter()
                        .enumerate()
                    {
                        if bad != d {
                            wrong[k] += 1;
                        }
                    }
                    for hi in [-2, -1, 1, 2] {
                        let h = rational(hi, 16);
                        assert!(
                            (p.forward_difference(&x, &h).unwrap() - &d).abs()
                                <= p.difference_error_bound(&x, &h)
                        );
                        differences += 1;
                    }
                    values += 1;
                }
            }
        }
        assert_eq!((values, differences), (6561, 26244));
        assert!(wrong.iter().all(|n| *n > 0));
    }
    #[test]
    fn boundary_and_stationarity_controls() {
        let zero = Polynomial(vec![]);
        let id = Polynomial(vec![rational(0, 1), rational(1, 1)]);
        let cube = Polynomial(vec![
            rational(0, 1),
            rational(0, 1),
            rational(0, 1),
            rational(1, 1),
        ]);
        let square = Polynomial(vec![rational(0, 1), rational(0, 1), rational(1, 1)]);
        assert_eq!(zero.value(&rational(2, 1)), rational(0, 1));
        assert_eq!(zero.derivative(), zero);
        assert_eq!(zero.multiply(&id), zero);
        assert_eq!(
            id.forward_difference(&rational(1, 1), &rational(0, 1)),
            Err(Refusal::ZeroStep)
        );
        for eps in [rational(0, 1), rational(-1, 1)] {
            assert_eq!(
                id.epsilon_radius(&rational(0, 1), &eps),
                Err(Refusal::NonpositiveEpsilon)
            );
        }
        assert_eq!(id.derivative().value(&rational(1, 1)), rational(1, 1));
        for i in 0..=16 {
            let x = rational(i, 16);
            assert!(id.value(&x) <= id.value(&rational(1, 1)));
        }
        assert!(cube.derivative().value(&rational(0, 1)).is_zero());
        for h in [rational(1, 2), rational(1, 16), rational(1, 256)] {
            assert!(cube.value(&(-&h)) < rational(0, 1));
            assert!(cube.value(&h) > rational(0, 1));
            assert_eq!(h.abs() / &h, rational(1, 1));
            assert_eq!((-&h).abs() / (-&h), rational(-1, 1));
            assert!(square.value(&h) > rational(0, 1));
        }
        assert_eq!(square.derivative().value(&rational(0, 1)), rational(0, 1));
        assert_eq!(square.derivative().value(&rational(1, 1)), rational(2, 1));
    }

    #[test]
    fn calculus_actual_comparison() {
        if std::env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() != Ok("1") {
            eprintln!("skipped calculus_actual_comparison: set OMEGA_TEST_LEAN_MUTATIONS=1");
            return;
        }
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let text = comparison_text();
        let saved = root.join("dag/derivations/09_information/der_9125/evidence/comparison.tsv");
        if std::env::var("OMEGA_CALCULUS_RECORD_FIXTURE").as_deref() == Ok("1") {
            assert!(!saved.exists(), "initial recording only");
            std::fs::write(&saved, &text).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(&saved)
                .unwrap()
                .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/ordered-calculus-fresh.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.OrderedFieldCalculus"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = |p: &std::path::Path| {
            std::process::Command::new("lake")
                .args([
                    "env",
                    "lean",
                    "--run",
                    "dag/derivations/09_information/der_9125/evidence/CalculusOracle.lean",
                ])
                .arg(p)
                .current_dir(&root)
                .output()
                .unwrap()
        };
        let good = run(&fresh);
        assert!(
            good.status.success(),
            "{}{}",
            String::from_utf8_lossy(&good.stdout),
            String::from_utf8_lossy(&good.stderr)
        );
        assert_eq!(
            String::from_utf8(good.stdout).unwrap().trim(),
            "ORDERED CALCULUS VERIFIED: 1440 polynomial quotient rows and 729 product rows"
        );
        let rows: Vec<_> = text.lines().map(str::to_owned).collect();
        let mut bads = Vec::new();
        for (label, row, col, bad) in [
            ("identity", 0, 1, "99"),
            ("value", 0, 5, "999/1"),
            ("derivative", 0, 6, "999/1"),
            ("quotient", 0, 7, "999/1"),
            ("error", 0, 8, "999/1"),
            ("product", 1440, 4, "999/1"),
            ("product_rule", 1440, 5, "999/1"),
            ("noncanonical", 0, 5, "0/2"),
            ("zero_denominator", 0, 5, "0/0"),
        ] {
            let mut altered = rows.clone();
            let mut t: Vec<_> = altered[row].split(' ').map(str::to_owned).collect();
            t[col] = bad.into();
            altered[row] = t.join(" ");
            bads.push((label, altered.join("\n") + "\n"));
        }
        bads.push(("missing_row", rows[..2168].join("\n") + "\n"));
        let mut swapped = rows.clone();
        swapped.swap(0, 1);
        bads.push(("ordering", swapped.join("\n") + "\n"));
        let mut duplicate = rows.clone();
        duplicate[1] = duplicate[0].clone();
        bads.push(("duplicate", duplicate.join("\n") + "\n"));
        bads.push(("missing_final_newline", text.trim_end().to_owned()));
        assert_eq!(bads.len(), 13);
        for (label, bad) in bads {
            let p = root.join(".lake/ordered-calculus-corrupt.tsv");
            std::fs::write(&p, bad).unwrap();
            let r = run(&p);
            assert!(!r.status.success(), "survived {label}");
            let log = format!(
                "{}{}",
                String::from_utf8_lossy(&r.stdout),
                String::from_utf8_lossy(&r.stderr)
            );
            assert!(
                log.contains("ordered-calculus:"),
                "unexpected {label}: {log}"
            );
        }
    }
}
