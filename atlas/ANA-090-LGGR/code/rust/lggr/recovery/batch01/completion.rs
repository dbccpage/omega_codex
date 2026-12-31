//! Finite stage formula. This is not a 2-adic completion.

pub fn x_at(n: u32) -> i128 {
    let mut x = 0i128;
    for k in 0..n {
        x -= (-2i128).pow(k);
    }
    x
}

pub fn closed_form_holds(n: u32) -> bool {
    3 * x_at(n + 1) + 1 == (-2i128).pow(n + 1)
}

pub fn step_divisible_by_power(n: u32) -> bool {
    let step = x_at(n + 1) - x_at(n);
    let modulus = 1i128 << n;
    step % modulus == 0
}
