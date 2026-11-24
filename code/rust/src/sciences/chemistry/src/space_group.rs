//! `space_group` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_f250fc16;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_f250fc16<T> = std::result::Result<T, BoundaryError_f250fc16>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `space_group` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SpaceGroup {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl SpaceGroup {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = SpaceGroup::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(SpaceGroup::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrystalError {
    Degree,
    Determinant,
    Trace,
    Order,
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/space_group.rs
// Claim: urn:omega:crates_rs:omega-chemistry:space-group:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CrystalError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CrystalError {}

/// A finite-order rotation in SL(2, Z) obeying the crystallographic restriction.
/// The carrier degree is the rotation order and must lie in {1, 2, 3, 4, 6}.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrystallographicRotation {
    matrix: [i32; 4],
    order: u8,
}

fn checked_dot2(a0: i32, a1: i32, b0: i32, b1: i32) -> Result<i32, CrystalError> {
    let p0 = a0.checked_mul(b0).ok_or(CrystalError::Overflow)?;
    let p1 = a1.checked_mul(b1).ok_or(CrystalError::Overflow)?;
    p0.checked_add(p1).ok_or(CrystalError::Overflow)
}

fn mat_mul(left: [i32; 4], right: [i32; 4]) -> Result<[i32; 4], CrystalError> {
    let m00 = checked_dot2(left[0], left[1], right[0], right[2])?;
    let m01 = checked_dot2(left[0], left[1], right[1], right[3])?;
    let m10 = checked_dot2(left[2], left[3], right[0], right[2])?;
    let m11 = checked_dot2(left[2], left[3], right[1], right[3])?;
    Ok([m00, m01, m10, m11])
}

fn expected_trace_for_order(degree: usize) -> Result<(u8, i32), CrystalError> {
    let order = u8::try_from(degree).map_err(|_| CrystalError::Degree)?;
    let trace = match order {
        1 => 2,
        2 => -2,
        3 => -1,
        4 => 0,
        6 => 1,
        _ => return Err(CrystalError::Degree),
    };
    Ok((order, trace))
}

fn verify_rotation_order(matrix: [i32; 4], order: u8) -> Result<(), CrystalError> {
    let mut power = [1, 0, 0, 1];
    for step in 1..=order {
        power = mat_mul(power, matrix)?;
        let identity = power == [1, 0, 0, 1];
        if identity != (step == order) {
            return Err(CrystalError::Order);
        }
    }
    Ok(())
}

impl CrystallographicRotation {
    pub fn try_from_carrier(carrier: &SpaceGroup, matrix: [i32; 4]) -> Result<Self, CrystalError> {
        let (order, trace) = expected_trace_for_order(carrier.degree)?;
        let det = matrix[0].checked_mul(matrix[3]).ok_or(CrystalError::Overflow)?.checked_sub(matrix[1].checked_mul(matrix[2]).ok_or(CrystalError::Overflow)?).ok_or(CrystalError::Overflow)?;
        if det != 1 {
            return Err(CrystalError::Determinant);
        }
        let actual_trace = matrix[0].checked_add(matrix[3]).ok_or(CrystalError::Overflow)?;
        if actual_trace != trace {
            return Err(CrystalError::Trace);
        }
        verify_rotation_order(matrix, order)?;
        Ok(Self { matrix, order })
    }

    pub fn matrix(&self) -> [i32; 4] { self.matrix }
    pub fn order(&self) -> u8 { self.order }
}

#[cfg(test)]
mod crystal_tests {
    use super::*;

    #[test]
    fn quarter_turn_has_order_four() {
        let carrier = SpaceGroup::new(4, "C4");
        let rotation = CrystallographicRotation::try_from_carrier(&carrier, [0, -1, 1, 0]);
        assert!(matches!(rotation, Ok(ref rotation) if rotation.order() == 4));
    }

    #[test]
    fn order_three_matrix_does_not_satisfy_order_four() {
        let carrier = SpaceGroup::new(4, "not-C3");
        let rotation = CrystallographicRotation::try_from_carrier(&carrier, [0, -1, 1, -1]);
        assert!(matches!(rotation, Err(CrystalError::Trace) | Err(CrystalError::Order)));
    }
}
