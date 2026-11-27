use omega_codex_kernels::lggr_recovery::batch01::completion::{
    closed_form_holds, step_divisible_by_power, x_at,
};

#[test]
fn stage_formula_holds_through_thirty() {
    assert_eq!(x_at(0), 0);
    assert_eq!(x_at(1), -1);
    assert_eq!(3 * x_at(1) + 1, -2);
    for n in 0..30 {
        assert!(closed_form_holds(n), "closed form failed at {n}");
        assert!(step_divisible_by_power(n), "divisibility failed at {n}");
    }
}

#[test]
fn one_modulus_does_not_stand_in_for_every_modulus() {
    let x = 1i128;
    let value = 3 * x + 1;
    assert_eq!(value % 4, 0);
    assert_ne!(value % 8, 0);
}
