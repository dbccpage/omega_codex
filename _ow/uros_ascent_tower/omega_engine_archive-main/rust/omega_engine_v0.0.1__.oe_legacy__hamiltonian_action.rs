
pub fn hamiltonian_operator_action<T>(
    state: &T,
    creation_operator_fn: impl Fn(&T) -> T,
    annihilation_operator_fn: impl Fn(&T) -> T,
    hbar_omega: f64, // Constant hbar * omega
) -> T
where
    T: std::ops::Add<Output = T> + std::ops::Mul<f64, Output = T> + Clone,
{
    let state_annihilated = annihilation_operator_fn(state);
    let term_adagger_a = creation_operator_fn(&state_annihilated);

    let term_half_identity = state.clone() * 0.5;

    let inner_sum = term_adagger_a + term_half_identity;

    inner_sum * hbar_omega
}
