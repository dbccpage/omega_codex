/// Diagnostic only.
/// This is NOT h₁ and MUST NOT be used for descent or acceptance.
pub fn sign_disagreement_residual_observable(
    pairs: &[(usize, usize)],
    sign_field: &[i8],
) -> Vec<f64> {
    pairs
        .iter()
        .map(|&(i, j)| {
            let left = sign_field.get(i).copied().unwrap_or(1);
            let right = sign_field.get(j).copied().unwrap_or(1);

            if left != right {
                1.0
            } else {
                0.0
            }
        })
        .collect()
}

#[deprecated(note = "Integer H¹ is forbidden. Use solve_l1_hodge for canonical h₁.")]
pub fn compute_h1_cohomology_forbidden(_: &[(usize, usize)], _: &[i8]) -> usize {
    0
}
