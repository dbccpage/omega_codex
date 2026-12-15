pub fn compute_normalized_abs_entropy(p: &[f64]) -> f64 {
    let sum: f64 = p.iter().map(|x| x.abs()).sum();
    if sum == 0.0 {
        return 0.0;
    }

    p.iter()
        .map(|x| {
            let q = x.abs() / sum;
            if q > 0.0 {
                -q * q.ln()
            } else {
                0.0
            }
        })
        .sum()
}
