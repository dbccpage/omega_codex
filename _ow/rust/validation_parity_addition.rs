// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_parity_addition.rs bytes=2782 sha256=5451919e4e699679b5a4452a8186f3e4da16142d3e17ff5983614d65361bf111
// Validation: Parity Addition â€” scalars/validation_parity_addition.rs
//
// Validates parity_add(a, b).

use crate::algebra::scalars::parity::parity_add;
use crate::types::Parity;

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum ParityAdditionViolation {
    InvolutionFailed { a: Parity, got: Parity },
    SymmetryFailed { a: Parity, b: Parity },
    KoszulSignFailed { msg: String },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

pub fn validate_parity_addition_laws() -> Result<(), ParityAdditionViolation> {
    let even = Parity::Even;
    let odd = Parity::Odd;

    let elements = [even, odd];

    for &a in &elements {
        // self_cancellation / involution
        if parity_add(a, a) != even {
            return Err(ParityAdditionViolation::InvolutionFailed {
                a,
                got: parity_add(a, a),
            });
        }
        // identity
        if parity_add(even, a) != a {
            // we'll map identity failure to KoszulSignFailed as a generic bucket
            // since the YAML only expects INVOLUTION, SYMMETRY, KOSZUL
            return Err(ParityAdditionViolation::KoszulSignFailed {
                msg: "Identity failed".into(),
            });
        }
        for &b in &elements {
            // commutativity / symmetry
            if parity_add(a, b) != parity_add(b, a) {
                return Err(ParityAdditionViolation::SymmetryFailed { a, b });
            }
            for &c in &elements {
                // associativity
                if parity_add(parity_add(a, b), c) != parity_add(a, parity_add(b, c)) {
                    return Err(ParityAdditionViolation::KoszulSignFailed {
                        msg: "Associativity failed".into(),
                    });
                }
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parity_addition_validation() {
        assert!(validate_parity_addition_laws().is_ok());
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_parity_addition.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_parity_addition.rs bytes=2227 sha256=500003f925141a9ba3be047646801c80f533cbefcae2d44298793b91ce68ab1b
// Validation: Parity Addition — scalars/validation_parity_addition.rs
//
// Validates parity_add(a, b).

use crate::obstruction_engine::algebra::scalars::parity::parity_add;
use crate::obstruction_engine::types::Parity;

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum ParityAdditionViolation {
    InvolutionFailed { a: Parity, got: Parity },
    SymmetryFailed { a: Parity, b: Parity },
    KoszulSignFailed { msg: String },
}

// ─── Validators ──────────────────────────────────────────────

pub fn validate_parity_addition_laws() -> Result<(), ParityAdditionViolation> {
    let even = Parity::Even;
    let odd = Parity::Odd;

    let elements = [even, odd];

    for &a in &elements {
        // self_cancellation / involution
        if parity_add(a, a) != even {
            return Err(ParityAdditionViolation::InvolutionFailed { a, got: parity_add(a, a) });
        }
        // identity
        if parity_add(even, a) != a {
            // we'll map identity failure to KoszulSignFailed as a generic bucket 
            // since the YAML only expects INVOLUTION, SYMMETRY, KOSZUL
            return Err(ParityAdditionViolation::KoszulSignFailed { msg: "Identity failed".into() });
        }
        for &b in &elements {
            // commutativity / symmetry
            if parity_add(a, b) != parity_add(b, a) {
                return Err(ParityAdditionViolation::SymmetryFailed { a, b });
            }
            for &c in &elements {
                // associativity
                if parity_add(parity_add(a, b), c) != parity_add(a, parity_add(b, c)) {
                    return Err(ParityAdditionViolation::KoszulSignFailed { msg: "Associativity failed".into() });
                }
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parity_addition_validation() {
        assert!(validate_parity_addition_laws().is_ok());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_parity_addition.rs
