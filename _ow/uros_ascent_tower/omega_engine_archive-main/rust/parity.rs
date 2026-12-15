use crate::obstruction_engine::types::Parity;

pub fn parity_add(left: Parity, right: Parity) -> Parity {
    match (left, right) {
        (Parity::Even, Parity::Even) | (Parity::Odd, Parity::Odd) => Parity::Even,
        _ => Parity::Odd,
    }
}

pub fn koszul_sign(left: Parity, right: Parity) -> i8 {
    if left == Parity::Odd && right == Parity::Odd {
        -1
    } else {
        1
    }
}
