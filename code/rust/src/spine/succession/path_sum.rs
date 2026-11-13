//! DER-344. The path sum on finite paths and its composition law.
//!
//! Lean module mirrored on finite instances: `WitnessedDifference.PathSum`
//! (`lean4/WitnessedDifference/PathSum.lean`): `sum`, `sum_swap`, `amp`, `amp_compose`,
//! `words`, `through`, `pathWeight`, `amp_eq_sum_over_paths`, `pathWeight_is_phase`,
//! `sign_two_step`, `sign_single_sum_zero`, `sign_linear_cancels`.
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! Supplied here as in the Lean module: that amplitudes of different paths add, the listed
//! set of configurations and the one-step amplitude. Exact integer arithmetic (`i128`);
//! every loop is over a stated finite range. A mirror on finite instances, not a proof, and
//! no statement about a root of unity beyond the sign, a limit or a physical system.

/// A one-step amplitude on the configurations `0..n`: `k[a][b]`.
pub type Kernel = Vec<Vec<i128>>;

/// Lean `amp`: the amplitude from `a` to `b` with `n` middle configurations, each summed
/// over `cfg`. Computed by the recursion of the Lean definition.
pub fn amp(k: &Kernel, cfg: &[usize], n: usize, a: usize, b: usize) -> i128 {
    if n == 0 {
        k[a][b]
    } else {
        cfg.iter().map(|&x| k[a][x] * amp(k, cfg, n - 1, x, b)).sum()
    }
}

/// Lean `words`: all lists of `n` middle configurations, in the order of the Lean definition.
pub fn words(cfg: &[usize], n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![Vec::new()];
    }
    let shorter = words(cfg, n - 1);
    let mut out = Vec::new();
    for &x in cfg {
        for w in &shorter {
            let mut v = Vec::with_capacity(n);
            v.push(x);
            v.extend_from_slice(w);
            out.push(v);
        }
    }
    out
}

/// Lean `pathWeight` of `through a mids b`: the product of the one-step amplitudes along
/// the path `a, mids.., b`.
pub fn path_weight(k: &Kernel, a: usize, mids: &[usize], b: usize) -> i128 {
    let mut at = a;
    let mut w = 1i128;
    for &x in mids.iter().chain(std::iter::once(&b)) {
        w *= k[at][x];
        at = x;
    }
    w
}

/// The right side of Lean `amp_eq_sum_over_paths`.
pub fn sum_over_paths(k: &Kernel, cfg: &[usize], n: usize, a: usize, b: usize) -> i128 {
    words(cfg, n).iter().map(|w| path_weight(k, a, w, b)).sum()
}

/// The sign `(-1)^s`.
pub fn sign(s: u64) -> i128 {
    if s % 2 == 0 {
        1
    } else {
        -1
    }
}

/// Lean `sq`: the squared difference of two configurations.
pub fn sq(x: u64, y: u64) -> u64 {
    let d = x.abs_diff(y);
    d * d
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every kernel on `0..n` with entries drawn from `vals`, by index.
    fn kernel(n: usize, vals: &[i128], mut code: usize) -> Kernel {
        let mut k = vec![vec![0i128; n]; n];
        for row in k.iter_mut() {
            for e in row.iter_mut() {
                *e = vals[code % vals.len()];
                code /= vals.len();
            }
        }
        k
    }

    /// `amp_compose` on all 625 kernels on two configurations with entries in
    /// {-2, -1, 0, 1, 3}, for all `m, n <= 3` and all ends; also with a listed set that
    /// repeats and one that omits a configuration (the Lean statement takes any list).
    #[test]
    fn composition_is_exact_on_two_configurations() {
        let vals = [-2i128, -1, 0, 1, 3];
        let lists: [&[usize]; 3] = [&[0, 1], &[1, 1, 0], &[1]];
        let mut cases = 0u64;
        for code in 0..625 {
            let k = kernel(2, &vals, code);
            for cfg in lists {
                for m in 0..=3 {
                    for n in 0..=3 {
                        for a in 0..2 {
                            for b in 0..2 {
                                let cut: i128 = cfg
                                    .iter()
                                    .map(|&x| amp(&k, cfg, m, a, x) * amp(&k, cfg, n, x, b))
                                    .sum();
                                assert_eq!(amp(&k, cfg, m + n + 1, a, b), cut);
                                cases += 1;
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(cases, 625 * 3 * 16 * 4);
    }

    /// `amp_compose` and `amp_eq_sum_over_paths` on all 512 kernels on three configurations
    /// with entries in {-1, 1} (signs), `m + n + 1 <= 4`.
    #[test]
    fn composition_and_path_sum_on_three_sign_configurations() {
        let cfg = [0usize, 1, 2];
        for code in 0..512 {
            let k = kernel(3, &[-1, 1], code);
            for a in 0..3 {
                for b in 0..3 {
                    for n in 0..=4 {
                        assert_eq!(amp(&k, &cfg, n, a, b), sum_over_paths(&k, &cfg, n, a, b));
                    }
                    for m in 0..=1 {
                        for n in 0..=2 {
                            let cut: i128 =
                                cfg.iter().map(|&x| amp(&k, &cfg, m, a, x) * amp(&k, &cfg, n, x, b)).sum();
                            assert_eq!(amp(&k, &cfg, m + n + 1, a, b), cut);
                        }
                    }
                }
            }
        }
    }

    /// `amp_eq_sum_over_paths` on all 625 kernels on two configurations, `n <= 5`; the
    /// number of paths is `|cfg|^n`.
    #[test]
    fn amplitude_is_the_sum_over_paths() {
        let vals = [-2i128, -1, 0, 1, 3];
        let cfg = [0usize, 1];
        for n in 0..=5 {
            assert_eq!(words(&cfg, n).len(), 1 << n);
        }
        for code in 0..625 {
            let k = kernel(2, &vals, code);
            for n in 0..=5 {
                for a in 0..2 {
                    for b in 0..2 {
                        assert_eq!(amp(&k, &cfg, n, a, b), sum_over_paths(&k, &cfg, n, a, b));
                    }
                }
            }
        }
    }

    /// The amplitude is not the weight of any single path in general: for the all-ones
    /// kernel it counts the paths.
    #[test]
    fn all_ones_kernel_counts_paths() {
        let k = vec![vec![1i128; 3]; 3];
        let cfg = [0usize, 1, 2];
        for n in 0..=5u32 {
            assert_eq!(amp(&k, &cfg, n as usize, 0, 2), 3i128.pow(n));
        }
    }

    /// Lean `sign_two_step`, `sign_single_sum_zero`, `sign_linear_cancels`.
    #[test]
    fn sign_fixtures() {
        let k: Kernel = (0..2u64).map(|x| (0..2u64).map(|y| sign(sq(x, y))).collect()).collect();
        let cfg = [0usize, 1];
        for a in 0..2 {
            for b in 0..2 {
                assert_eq!(amp(&k, &cfg, 1, a, b), 2 * k[a][b]);
            }
        }
        assert_eq!((0..2u64).map(|y| sign(y * y)).sum::<i128>(), 0);
        assert_eq!((0..2u64).map(sign).sum::<i128>(), 0);
    }

    /// Beyond the Lean fixture: on `0..n` with the squared-difference cost and signs, the
    /// middle sum is `n` times the sign of the direct step. The reason is parity:
    /// `(x - a)^2 + (b - x)^2` has the parity of `a + b`, so no term depends on `x`.
    /// Witnessed for `n = 2, 3, 4, 6` only.
    #[test]
    fn sign_middle_sum_on_larger_sets() {
        for n in [2usize, 3, 4, 6] {
            let k: Kernel =
                (0..n as u64).map(|x| (0..n as u64).map(|y| sign(sq(x, y))).collect()).collect();
            let cfg: Vec<usize> = (0..n).collect();
            for a in 0..n {
                for b in 0..n {
                    assert_eq!(amp(&k, &cfg, 1, a, b), n as i128 * k[a][b]);
                }
            }
        }
    }
}
