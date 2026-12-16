//! Two-element multiplicative sign algebra.
//!
//! Closed on `{SignPos, SignNeg}`.
//! Encoding sign multiplication (parity combination) at the type level.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignPos;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignNeg;

/// Runtime mapping for type-level signs, to allow bridging
/// between compile-time proofs and runtime physical states.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeSign {
    Pos,
    Neg,
}

pub trait ReifySign {
    const VALUE: RuntimeSign;
}

impl ReifySign for SignPos {
    const VALUE: RuntimeSign = RuntimeSign::Pos;
}

impl ReifySign for SignNeg {
    const VALUE: RuntimeSign = RuntimeSign::Neg;
}

mod private {
    pub trait Sealed {}
    impl Sealed for super::SignPos {}
    impl Sealed for super::SignNeg {}
}

/// Type-level sign multiplication (parity combination).
/// Represents the {+1, -1} multiplicative group.
pub trait SignMul<Rhs: private::Sealed>: private::Sealed {
    type Output: private::Sealed + ReifySign;
}

impl SignMul<SignPos> for SignPos {
    type Output = SignPos;
}
impl SignMul<SignNeg> for SignPos {
    type Output = SignNeg;
}
impl SignMul<SignPos> for SignNeg {
    type Output = SignNeg;
}
impl SignMul<SignNeg> for SignNeg {
    type Output = SignPos;
}

#[cfg(test)]
mod type_tests {
    use super::*;

    // Compile-time witness asserting closed operations
    const _: () = {
        // (+) * (+) = (+)
        let _pos_pos: <SignPos as SignMul<SignPos>>::Output = SignPos;
        // (+) * (-) = (-)
        let _pos_neg: <SignPos as SignMul<SignNeg>>::Output = SignNeg;
        // (-) * (+) = (-)
        let _neg_pos: <SignNeg as SignMul<SignPos>>::Output = SignNeg;
        // (-) * (-) = (+)
        let _neg_neg: <SignNeg as SignMul<SignNeg>>::Output = SignPos;
    };
}
