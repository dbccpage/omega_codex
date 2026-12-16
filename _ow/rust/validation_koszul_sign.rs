// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_koszul_sign.rs bytes=2529 sha256=f8f05ef98c787d2dd8f10f6555d9cb23bc558221e9fb13940d12a327e196da99
// Validation: Koszul Sign â€” scalars/validation_koszul_sign.rs
//
// Validates koszul_sign(a, b).

use crate::algebra::scalars::parity::koszul_sign;
use crate::types::Parity;

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum KoszulSignViolation {
    GenericViolation(String),
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

pub fn validate_koszul_sign_laws() -> Result<(), KoszulSignViolation> {
    let even = Parity::Even;
    let odd = Parity::Odd;

    let elements = [even, odd];

    for &a in &elements {
        for &b in &elements {
            if koszul_sign(a, b) != koszul_sign(b, a) {
                return Err(KoszulSignViolation::GenericViolation(format!(
                    "koszul symmetry failed for {:?} and {:?}",
                    a, b
                )));
            }
            let ks = koszul_sign(a, b);
            if ks != 1 && ks != -1 {
                return Err(KoszulSignViolation::GenericViolation(
                    "restricted_range: koszul_sign(a, b) in {-1, 1} failed".into(),
                ));
            }
        }
    }

    if koszul_sign(odd, odd) != -1 {
        return Err(KoszulSignViolation::GenericViolation(
            "koszul odd-odd failed".into(),
        ));
    }
    if koszul_sign(odd, even) != 1 {
        return Err(KoszulSignViolation::GenericViolation(
            "koszul odd-even failed".into(),
        ));
    }
    if koszul_sign(even, even) != 1 {
        return Err(KoszulSignViolation::GenericViolation(
            "koszul even-even failed".into(),
        ));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_koszul_sign_validation() {
        assert!(validate_koszul_sign_laws().is_ok());
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_koszul_sign.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_koszul_sign.rs bytes=2099 sha256=9addbeee4180918453cc089e47f3e206d9fce8b614d5a45a19687ed6625f7ea7
// Validation: Koszul Sign — scalars/validation_koszul_sign.rs
//
// Validates koszul_sign(a, b).

use crate::obstruction_engine::algebra::scalars::parity::koszul_sign;
use crate::obstruction_engine::types::Parity;

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum KoszulSignViolation {
    GenericViolation(String),
}

// ─── Validators ──────────────────────────────────────────────

pub fn validate_koszul_sign_laws() -> Result<(), KoszulSignViolation> {
    let even = Parity::Even;
    let odd = Parity::Odd;

    let elements = [even, odd];

    for &a in &elements {
        for &b in &elements {
            if koszul_sign(a, b) != koszul_sign(b, a) {
                return Err(KoszulSignViolation::GenericViolation(format!(
                    "koszul symmetry failed for {:?} and {:?}",
                    a, b
                )));
            }
            let ks = koszul_sign(a, b);
            if ks != 1 && ks != -1 {
                return Err(KoszulSignViolation::GenericViolation(
                    "restricted_range: koszul_sign(a, b) in {-1, 1} failed".into(),
                ));
            }
        }
    }

    if koszul_sign(odd, odd) != -1 {
        return Err(KoszulSignViolation::GenericViolation(
            "koszul odd-odd failed".into(),
        ));
    }
    if koszul_sign(odd, even) != 1 {
        return Err(KoszulSignViolation::GenericViolation(
            "koszul odd-even failed".into(),
        ));
    }
    if koszul_sign(even, even) != 1 {
        return Err(KoszulSignViolation::GenericViolation(
            "koszul even-even failed".into(),
        ));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_koszul_sign_validation() {
        assert!(validate_koszul_sign_laws().is_ok());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_koszul_sign.rs
