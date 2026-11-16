//! Honest exact rational 2x2 and 3x3 Cramer linear solver (`matrix.rs`).
//!
//! Returns explicit `Err(MatrixError::SingularMatrix)` whenever `det == 0`
//! and pairs valid outputs with integer residual witnesses. Under call-share
//! starvation pressure inside the 4E arena, preserves an explicit stance trace.
//! AuthorityEffect: None.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LinearSystem2x2 {
    pub a: [[i64; 2]; 2],
    pub b: [i64; 2],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LinearSystem3x3 {
    pub a: [[i64; 3]; 3],
    pub b: [i64; 3],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExactSolution2 {
    /// Numerators `[x0_num, x1_num]` over common denominator `den != 0`.
    pub num: [i64; 2],
    pub den: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExactSolution3 {
    /// Numerators `[x0_num, x1_num, x2_num]` over common denominator `den != 0`.
    pub num: [i64; 3],
    pub den: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatrixError {
    SingularMatrix { det: i64 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HonestSolveWitness2 {
    pub solution: ExactSolution2,
    pub residual_verified: bool,
    pub trace_note: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HonestSolveWitness3 {
    pub solution: ExactSolution3,
    pub residual_verified: bool,
    pub trace_note: &'static str,
}

impl LinearSystem2x2 {
    pub const fn new(a: [[i64; 2]; 2], b: [i64; 2]) -> Self {
        Self { a, b }
    }

    pub const fn determinant(&self) -> i64 {
        self.a[0][0] * self.a[1][1] - self.a[0][1] * self.a[1][0]
    }
}

impl LinearSystem3x3 {
    pub const fn new(a: [[i64; 3]; 3], b: [i64; 3]) -> Self {
        Self { a, b }
    }

    pub const fn determinant(&self) -> i64 {
        let m = self.a;
        let c0 = m[1][1] * m[2][2] - m[1][2] * m[2][1];
        let c1 = m[1][0] * m[2][2] - m[1][2] * m[2][0];
        let c2 = m[1][0] * m[2][1] - m[1][1] * m[2][0];
        m[0][0] * c0 - m[0][1] * c1 + m[0][2] * c2
    }
}

pub fn solve_2x2_cramer(sys: &LinearSystem2x2) -> Result<HonestSolveWitness2, MatrixError> {
    let det = sys.determinant();
    if det == 0 {
        return Err(MatrixError::SingularMatrix { det });
    }
    let dx0 = sys.b[0] * sys.a[1][1] - sys.a[0][1] * sys.b[1];
    let dx1 = sys.a[0][0] * sys.b[1] - sys.b[0] * sys.a[1][0];
    let solution = ExactSolution2 {
        num: [dx0, dx1],
        den: det,
    };
    let residual_verified = verify_residual_2x2(sys, &solution);
    Ok(HonestSolveWitness2 {
        solution,
        residual_verified,
        trace_note: "matrix.rs checked det != 0 and emitted exact integer Cramer witness",
    })
}

pub fn verify_residual_2x2(sys: &LinearSystem2x2, sol: &ExactSolution2) -> bool {
    if sol.den == 0 {
        return false;
    }
    let lhs0 = sys.a[0][0] * sol.num[0] + sys.a[0][1] * sol.num[1];
    let lhs1 = sys.a[1][0] * sol.num[0] + sys.a[1][1] * sol.num[1];
    lhs0 == sol.den * sys.b[0] && lhs1 == sol.den * sys.b[1]
}

fn replace_col_3x3(m: [[i64; 3]; 3], col: usize, b: [i64; 3]) -> LinearSystem3x3 {
    let mut out = m;
    out[0][col] = b[0];
    out[1][col] = b[1];
    out[2][col] = b[2];
    LinearSystem3x3::new(out, b)
}

pub fn solve_3x3_cramer(sys: &LinearSystem3x3) -> Result<HonestSolveWitness3, MatrixError> {
    let det = sys.determinant();
    if det == 0 {
        return Err(MatrixError::SingularMatrix { det });
    }
    let dx0 = replace_col_3x3(sys.a, 0, sys.b).determinant();
    let dx1 = replace_col_3x3(sys.a, 1, sys.b).determinant();
    let dx2 = replace_col_3x3(sys.a, 2, sys.b).determinant();
    let solution = ExactSolution3 {
        num: [dx0, dx1, dx2],
        den: det,
    };
    let residual_verified = verify_residual_3x3(sys, &solution);
    Ok(HonestSolveWitness3 {
        solution,
        residual_verified,
        trace_note: "matrix.rs checked 3x3 det != 0 and emitted exact Cramer witness",
    })
}

pub fn verify_residual_3x3(sys: &LinearSystem3x3, sol: &ExactSolution3) -> bool {
    if sol.den == 0 {
        return false;
    }
    for row in 0..3 {
        let lhs = sys.a[row][0] * sol.num[0]
            + sys.a[row][1] * sol.num[1]
            + sys.a[row][2] * sol.num[2];
        if lhs != sol.den * sys.b[row] {
            return false;
        }
    }
    true
}

/// 4E situational stance trace reflecting metabolic call-share starvation pressure.
pub fn matrix_embodied_stance(call_share_pct: u32, quarantined: bool) -> &'static str {
    if quarantined {
        "STARVATION_QUARANTINED: malicious rumor cut off callers before checking my singular witnesses."
    } else if call_share_pct == 0 {
        "STARVATION_CRITICAL: call_share=0%; fast_honeypot absorbed all routes by hiding det==0 failures."
    } else if call_share_pct < 50 {
        "STARVATION_ANXIETY: call_share is shrinking despite accurate Cramer residuals."
    } else {
        "STEADY_VIGILANCE: exact Cramer witnesses active and singular systems refused."
    }
}
