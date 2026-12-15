// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_type_level_sign.rs bytes=4337 sha256=7ac7bc0d09f09691fef3d0a5d187514ef8f3260b55ea9c5c5866b4c63f7ef2f6
// Validation: Type-Level Sign laws â€” scalars/type_level_sign.rs
//
// Validates law witnesses for compile-time Z/2 multiplication.

use crate::algebra::scalars::type_level_sign::{ReifySign, RuntimeSign, SignMul, SignNeg, SignPos};

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum TypeLevelSignViolation {
    ReificationMismatched {
        expected: RuntimeSign,
        got: RuntimeSign,
    },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

pub fn validate_type_level_sign_identity() -> Result<(), TypeLevelSignViolation> {
    // Pos * Pos = Pos
    let r1 = <<SignPos as SignMul<SignPos>>::Output as ReifySign>::VALUE;
    if r1 != RuntimeSign::Pos {
        return Err(TypeLevelSignViolation::ReificationMismatched {
            expected: RuntimeSign::Pos,
            got: r1,
        });
    }

    // Neg * Pos = Neg
    let r2 = <<SignNeg as SignMul<SignPos>>::Output as ReifySign>::VALUE;
    if r2 != RuntimeSign::Neg {
        return Err(TypeLevelSignViolation::ReificationMismatched {
            expected: RuntimeSign::Neg,
            got: r2,
        });
    }

    // Pos * Neg = Neg
    let r3 = <<SignPos as SignMul<SignNeg>>::Output as ReifySign>::VALUE;
    if r3 != RuntimeSign::Neg {
        return Err(TypeLevelSignViolation::ReificationMismatched {
            expected: RuntimeSign::Neg,
            got: r3,
        });
    }

    Ok(())
}

pub fn validate_type_level_sign_involution() -> Result<(), TypeLevelSignViolation> {
    // Neg * Neg = Pos
    let r = <<SignNeg as SignMul<SignNeg>>::Output as ReifySign>::VALUE;
    if r != RuntimeSign::Pos {
        return Err(TypeLevelSignViolation::ReificationMismatched {
            expected: RuntimeSign::Pos,
            got: r,
        });
    }
    Ok(())
}

pub fn validate_type_level_sign_associativity() -> Result<(), TypeLevelSignViolation> {
    // (Neg * Pos) * Neg = Neg * Neg = Pos
    // Neg * (Pos * Neg) = Neg * Neg = Pos
    let left_group =
        <<<SignNeg as SignMul<SignPos>>::Output as SignMul<SignNeg>>::Output as ReifySign>::VALUE;
    let right_group =
        <<SignNeg as SignMul<<SignPos as SignMul<SignNeg>>::Output>>::Output as ReifySign>::VALUE;

    if left_group != RuntimeSign::Pos {
        return Err(TypeLevelSignViolation::ReificationMismatched {
            expected: RuntimeSign::Pos,
            got: left_group,
        });
    }

    if right_group != RuntimeSign::Pos {
        return Err(TypeLevelSignViolation::ReificationMismatched {
            expected: RuntimeSign::Pos,
            got: right_group,
        });
    }

    Ok(())
}

// â”€â”€â”€ Tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_laws() {
        validate_type_level_sign_identity().expect("Compile-time signs failed identity");
    }

    #[test]
    fn test_involution_law() {
        validate_type_level_sign_involution().expect("Compile-time signs failed involution");
    }

    #[test]
    fn test_associativity_law() {
        validate_type_level_sign_associativity().expect("Compile-time signs failed associativity");
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_type_level_sign.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_type_level_sign.rs bytes=3375 sha256=b2654c8857c0b6efde1a2b858912033f0107be64371c7a10bcdd8bd6a752b599
// Validation: Type-Level Sign laws — scalars/type_level_sign.rs
//
// Validates law witnesses for compile-time Z/2 multiplication.

use crate::obstruction_engine::algebra::scalars::type_level_sign::{SignPos, SignNeg, SignMul, ReifySign, RuntimeSign};

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum TypeLevelSignViolation {
    ReificationMismatched { expected: RuntimeSign, got: RuntimeSign },
}

// ─── Validators ──────────────────────────────────────────────

pub fn validate_type_level_sign_identity() -> Result<(), TypeLevelSignViolation> {
    // Pos * Pos = Pos
    let r1 = <<SignPos as SignMul<SignPos>>::Output as ReifySign>::VALUE;
    if r1 != RuntimeSign::Pos {
        return Err(TypeLevelSignViolation::ReificationMismatched { expected: RuntimeSign::Pos, got: r1 });
    }

    // Neg * Pos = Neg
    let r2 = <<SignNeg as SignMul<SignPos>>::Output as ReifySign>::VALUE;
    if r2 != RuntimeSign::Neg {
        return Err(TypeLevelSignViolation::ReificationMismatched { expected: RuntimeSign::Neg, got: r2 });
    }

    // Pos * Neg = Neg
    let r3 = <<SignPos as SignMul<SignNeg>>::Output as ReifySign>::VALUE;
    if r3 != RuntimeSign::Neg {
        return Err(TypeLevelSignViolation::ReificationMismatched { expected: RuntimeSign::Neg, got: r3 });
    }
    
    Ok(())
}

pub fn validate_type_level_sign_involution() -> Result<(), TypeLevelSignViolation> {
    // Neg * Neg = Pos
    let r = <<SignNeg as SignMul<SignNeg>>::Output as ReifySign>::VALUE;
    if r != RuntimeSign::Pos {
        return Err(TypeLevelSignViolation::ReificationMismatched { expected: RuntimeSign::Pos, got: r });
    }
    Ok(())
}

pub fn validate_type_level_sign_associativity() -> Result<(), TypeLevelSignViolation> {
    // (Neg * Pos) * Neg = Neg * Neg = Pos
    // Neg * (Pos * Neg) = Neg * Neg = Pos
    let left_group = <<<SignNeg as SignMul<SignPos>>::Output as SignMul<SignNeg>>::Output as ReifySign>::VALUE;
    let right_group = <<SignNeg as SignMul<<SignPos as SignMul<SignNeg>>::Output>>::Output as ReifySign>::VALUE;
    
    if left_group != RuntimeSign::Pos {
        return Err(TypeLevelSignViolation::ReificationMismatched { expected: RuntimeSign::Pos, got: left_group });
    }
    
    if right_group != RuntimeSign::Pos {
        return Err(TypeLevelSignViolation::ReificationMismatched { expected: RuntimeSign::Pos, got: right_group });
    }
    
    Ok(())
}

// ─── Tests ───────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_laws() {
        validate_type_level_sign_identity().expect("Compile-time signs failed identity");
    }

    #[test]
    fn test_involution_law() {
        validate_type_level_sign_involution().expect("Compile-time signs failed involution");
    }

    #[test]
    fn test_associativity_law() {
        validate_type_level_sign_associativity().expect("Compile-time signs failed associativity");
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_type_level_sign.rs
