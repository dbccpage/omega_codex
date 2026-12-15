
pub fn factorial(n: u64) -> u64 {
    (1..=n).product()
}

pub fn binom(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k); // symmetry
    (0..k).fold(1u64, |acc, i| acc * (n - i) / (i + 1))
}

pub fn stirling2(n: u64, k: u64) -> u64 {
    if n == 0 && k == 0 {
        return 1;
    }
    if n == 0 || k == 0 {
        return 0;
    }
    if k > n {
        return 0;
    }
    let mut dp = vec![vec![0u64; (k + 1) as usize]; (n + 1) as usize];
    dp[0][0] = 1;
    for i in 1..=(n as usize) {
        for j in 1..=(k as usize).min(i) {
            dp[i][j] = (j as u64) * dp[i - 1][j] + dp[i - 1][j - 1];
        }
    }
    dp[n as usize][k as usize]
}

pub fn partition_count(n: usize) -> u64 {
    let mut dp = vec![0u64; n + 1];
    dp[0] = 1;
    for k in 1..=n {
        for i in k..=n {
            dp[i] += dp[i - k];
        }
    }
    dp[n]
}

pub fn catalan(n: u64) -> u64 {
    binom(2 * n, n) / (n + 1)
}

pub fn generating_fn(coeffs: &[f64], x: f64) -> f64 {
    coeffs
        .iter()
        .enumerate()
        .map(|(i, &a)| a * x.powi(i as i32))
        .sum()
}

pub fn inclusion_exclusion(intersections: &[i64]) -> i64 {
    intersections
        .iter()
        .enumerate()
        .map(|(k, &s)| if k % 2 == 0 { s } else { -s })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_binom_8_choose_2() {
        assert_eq!(binom(8, 2), 28); // THE SBE dimension
    }

    #[test]
    fn test_catalan() {
        assert_eq!(catalan(4), 14);
    }

    #[test]
    fn test_partition_5() {
        assert_eq!(partition_count(5), 7);
    }

    #[test]
    fn test_stirling2() {
        assert_eq!(stirling2(4, 2), 7);
    }
}
