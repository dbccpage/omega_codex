//! Two power sums for six row ratios that are sixth roots of unity.
//! A histogram records multiplicity at exp(i*k*pi/3), k = 0 through 5.

use engine_number_theory::cyclotomic::Cyc12;
use serde::Serialize;

type Row = [usize; 6];

fn power_sum(row: &Row, roots: &[Cyc12; 6], power: usize) -> Cyc12 {
    row.iter()
        .fold(Cyc12::zero(), |sum, &k| sum.add(&roots[(power * k) % 6]))
}

#[derive(Serialize)]
pub struct CubeFiberReport {
    pub histograms_checked: usize,
    pub zero_moment_histograms: Vec<[usize; 6]>,
}

/// Enumerate sorted exponent rows, so each six-entry multiset occurs once.
pub fn verify_sixth_root_cube_fibers() -> Result<CubeFiberReport, &'static str> {
    let roots = std::array::from_fn(|k| Cyc12::zeta12(2 * k as i32));
    let mut report = CubeFiberReport {
        histograms_checked: 0,
        zero_moment_histograms: Vec::new(),
    };
    for mut code in 0..6usize.pow(6) {
        let row: Row = std::array::from_fn(|_| {
            let k = code % 6;
            code /= 6;
            k
        });
        if !row.is_sorted() {
            continue;
        }
        report.histograms_checked += 1;
        if !power_sum(&row, &roots, 1).is_zero() || !power_sum(&row, &roots, 2).is_zero() {
            continue;
        }
        let mut histogram = [0; 6];
        let mut sums = [Cyc12::zero(), Cyc12::zero()];
        for k in row {
            histogram[k] += 1;
            sums[k % 2] = sums[k % 2].add(&roots[k]);
        }
        if sums.iter().any(|value| !value.is_zero()) {
            return Err("a nonzero cube-fiber sum survived both moment checks");
        }
        report.zero_moment_histograms.push(histogram);
    }
    report.zero_moment_histograms.sort();
    let expected = [[0, 2, 0, 2, 0, 2], [1, 1, 1, 1, 1, 1], [2, 0, 2, 0, 2, 0]];
    if report.histograms_checked != 462 || report.zero_moment_histograms != expected {
        return Err("sixth-root census disagrees with the three predicted histograms");
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn six_entry_histograms_and_first_moment_control() {
        assert!(verify_sixth_root_cube_fibers().is_ok());
        let roots = std::array::from_fn(|k| Cyc12::zeta12(2 * k as i32));
        let row = [0, 0, 0, 3, 3, 3];
        assert!(power_sum(&row, &roots, 1).is_zero());
        assert!(!power_sum(&row, &roots, 2).is_zero());
    }
}
