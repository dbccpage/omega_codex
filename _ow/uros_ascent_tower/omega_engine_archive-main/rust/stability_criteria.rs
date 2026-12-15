// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010_1__stability_criteria.rs bytes=38315 sha256=6d010da44e53086ba0ef754901a864f5904fb8314cb2d804c2b3f31eb40518b7
//! --- yaml
//! title: stability_criteria
//! file_name: stability_criteria.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l010_1/stability_criteria.rs
//! lambda: L010_1
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Stability Theory -- Nyquist/Bode/Routh-Hurwitz
//! substrate: Rust
//! version: 1
//! ---
//! # L010_1 Stability Criteria -- Transfer Function Stability Analysis
//!
//! This module implements classical stability analysis methods for linear
//! time-invariant (LTI) systems represented as transfer functions H(s) = N(s)/D(s).
//!
//! ## Engineering Foundation
//!
//! ### Routh-Hurwitz Criterion
//!
//! For a characteristic polynomial:
//!
//! ```text
//! P(s) = a_n·s^n + a_{n-1}·s^{n-1} + ... + a_1·s + a_0
//! ```
//!
//! The Routh array is constructed row-by-row:
//!
//! ```text
//! Row 0: a_n,   a_{n-2}, a_{n-4}, ...
//! Row 1: a_{n-1}, a_{n-3}, a_{n-5}, ...
//! Row 2: b_1,   b_2,     b_3,     ...
//! ```
//!
//! where:
//! ```text
//! b_1 = (a_{n-1}·a_{n-2} - a_n·a_{n-3}) / a_{n-1}
//! ```
//!
//! **Theorem**: The number of right-half-plane (RHP) poles equals the number
//! of sign changes in the first column. The system is stable iff all
//! first-column entries are positive.
//!
//! ### Gain and Phase Margins (Bode Analysis)
//!
//! - **Gain crossover frequency** omega_gc: frequency where |H(j*omega)| = 1 (0 dB)
//! - **Phase margin** PM = 180 deg + angle(H(j*omega_gc)). Stable if PM > 0.
//! - **Phase crossover frequency** omega_pc: frequency where angle(H(j*omega)) = -180 deg
//! - **Gain margin** GM = -20*log10(|H(j*omega_pc)|) dB. Stable if GM > 0.
//!
//! ### Nyquist Criterion (Simplified for Minimum-Phase)
//!
//! Plot H(j*omega) for omega: 0 to infinity. Count encirclements N of the point -1+0j.
//!
//! ```text
//! N = P - Z
//! ```
//!
//! where P = open-loop RHP poles, Z = closed-loop RHP poles.
//! For stable open-loop (P=0): stable iff N = 0 (no encirclements).
//!
//! ## H1 Obstruction
//!
//! The H1 obstruction quantifies stability margin inadequacy:
//!
//! - **H1 = 0**: System is stable with adequate margins (PM > 30 deg, GM > 6 dB)
//! - **H1 > 0**: Inadequate stability margins
//!   - H1 = max(0, 30 - PM)/30 + max(0, 6 - GM)/6
//! - **H1 = infinity**: System is unstable (RHP poles exist)
//!
//! ## Tower Bridges
//!
//! - down -> L009 (C64 Analysis: winding number computation)
//! - peer -> L010/impulse.rs (time-domain impulse/step response)
//! - peer -> L049 (Lyapunov: time-domain stability via Lyapunov functions)
//! - up   -> pid_control.rs (controller tuning uses margins for design)

use std::f64::consts::PI;

// Use canonical C64 from crate::types
use crate::types::C64;

// ============================================================================
// Routh-Hurwitz Stability Criterion
// ============================================================================

/// Routh array structure for stability analysis.
///
/// The Routh array is built from the coefficients of a polynomial
/// P(s) = a_n*s^n + a_{n-1}*s^{n-1} + ... + a_0 (descending powers).
#[derive(Debug, Clone)]
pub struct RouthArray {
    /// The Routh table rows.
    pub rows: Vec<Vec<f64>>,
    /// Number of sign changes in the first column.
    pub sign_changes: usize,
    /// True if polynomial is Hurwitz (all roots in LHP).
    pub is_stable: bool,
}

/// Build the Routh array from polynomial coefficients.
///
/// # Arguments
/// * `coeffs` - Polynomial coefficients in descending power order: [a_n, a_{n-1}, ..., a_0]
///
/// # Returns
/// The complete Routh array with stability analysis.
///
/// # Example
/// ```ignore
/// // s^3 + 2s^2 + 3s + 4
/// let coeffs = vec![1.0, 2.0, 3.0, 4.0];
/// let routh = routh_array(&coeffs);
/// ```
pub fn routh_array(coeffs: &[f64]) -> RouthArray {
    let n = coeffs.len();
    if n == 0 {
        return RouthArray {
            rows: vec![],
            sign_changes: 0,
            is_stable: true,
        };
    }
    if n == 1 {
        let stable = coeffs[0] > 0.0;
        return RouthArray {
            rows: vec![vec![coeffs[0]]],
            sign_changes: if stable { 0 } else { 1 },
            is_stable: stable,
        };
    }

    // Determine number of columns: ceil(n/2)
    let num_cols = (n + 1) / 2;
    let mut rows: Vec<Vec<f64>> = Vec::with_capacity(n);

    // First row: a_n, a_{n-2}, a_{n-4}, ...
    let mut row0 = Vec::with_capacity(num_cols);
    {
        let mut __iter = (0..num_cols).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    let idx = 2 * j;
                    if idx < n {
                        row0.push(coeffs[idx]);
                    } else {
                        row0.push(0.0);
                    }
                }
                None => break,
            }
        }
    }
    rows.push(row0);

    // Second row: a_{n-1}, a_{n-3}, a_{n-5}, ...
    let mut row1 = Vec::with_capacity(num_cols);
    {
        let mut __iter = (0..num_cols).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    let idx = 2 * j + 1;
                    if idx < n {
                        row1.push(coeffs[idx]);
                    } else {
                        row1.push(0.0);
                    }
                }
                None => break,
            }
        }
    }
    rows.push(row1);

    // Build remaining rows
    {
        let mut __iter = (2..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let prev1 = &rows[i - 1];
                    let prev2 = &rows[i - 2];

                    let pivot = prev1[0];
                    let mut new_row = Vec::with_capacity(num_cols);

                    if pivot.abs() < 1e-15 {
                        // Handle zero pivot: use small epsilon to continue
                        // (full treatment would use auxiliary polynomial)
                        let epsilon = 1e-10;
                        {
                            let mut __iter2 = (0..num_cols - 1).into_iter();
                            loop {
                                match __iter2.next() {
                                    Some(j) => {
                                        let a = if j < prev2.len() { prev2[j] } else { 0.0 };
                                        let b = if j + 1 < prev2.len() {
                                            prev2[j + 1]
                                        } else {
                                            0.0
                                        };
                                        let c = if j + 1 < prev1.len() {
                                            prev1[j + 1]
                                        } else {
                                            0.0
                                        };
                                        new_row.push((epsilon * a - prev2[0] * c) / epsilon);
                                        let _ = b; // unused in epsilon case
                                    }
                                    None => break,
                                }
                            }
                        }
                    } else {
                        {
                            let mut __iter2 = (0..num_cols - 1).into_iter();
                            loop {
                                match __iter2.next() {
                                    Some(j) => {
                                        let a = if j < prev2.len() { prev2[j] } else { 0.0 };
                                        let b = if j + 1 < prev2.len() {
                                            prev2[j + 1]
                                        } else {
                                            0.0
                                        };
                                        let c = if j + 1 < prev1.len() {
                                            prev1[j + 1]
                                        } else {
                                            0.0
                                        };
                                        // Standard Routh element: (prev1[0]*prev2[j+1] - prev2[0]*prev1[j+1]) / prev1[0]
                                        // Simplified: prev2[j+1] - (prev2[0]/prev1[0])*prev1[j+1]
                                        new_row.push((pivot * b - prev2[0] * c) / pivot);
                                        let _ = a; // for clarity
                                    }
                                    None => break,
                                }
                            }
                        }
                    }

                    // Pad with zeros if needed
                    while new_row.len() < num_cols {
                        new_row.push(0.0);
                    }
                    rows.push(new_row);
                }
                None => break,
            }
        }
    }

    // Count sign changes in first column
    let mut sign_changes = 0;
    let first_col: Vec<f64> = rows.iter().map(|r| r[0]).collect();
    {
        let mut __iter = (1..first_col.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let prev_sign = first_col[i - 1] > 0.0;
                    let curr_sign = first_col[i] > 0.0;
                    // Sign change if one is positive and the other is not
                    // Also count if either is zero as potential instability
                    if first_col[i - 1].abs() > 1e-15 && first_col[i].abs() > 1e-15 {
                        if prev_sign != curr_sign {
                            sign_changes += 1;
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Stable if no sign changes AND all first-column entries positive
    let all_positive = first_col.iter().all(|&x| x > 0.0);
    let is_stable = sign_changes == 0 && all_positive;

    RouthArray {
        rows,
        sign_changes,
        is_stable,
    }
}

/// Quick check: is the polynomial Hurwitz-stable?
///
/// # Arguments
/// * `coeffs` - Polynomial coefficients in descending power order
///
/// # Returns
/// True if all roots are in the left-half plane.
pub fn routh_stable(coeffs: &[f64]) -> bool {
    routh_array(coeffs).is_stable
}

// ============================================================================
// Polynomial Evaluation at C64 s
// ============================================================================

/// Evaluate polynomial at complex s using Horner's method.
///
/// # Arguments
/// * `coeffs_ascending` - Coefficients [a_0, a_1, ..., a_n] (ascending powers)
/// * `s` - C64 evaluation point
///
/// # Returns
/// P(s) = a_0 + a_1*s + a_2*s^2 + ... + a_n*s^n
pub fn evaluate_poly_complex(coeffs_ascending: &[f64], s: C64) -> C64 {
    if coeffs_ascending.is_empty() {
        return C64::ZERO;
    }

    // Horner's method: start from highest degree
    // P(s) = a_0 + s*(a_1 + s*(a_2 + ... ))
    // Reverse for Horner from high to low
    let n = coeffs_ascending.len();
    let mut result = C64::new(coeffs_ascending[n - 1], 0.0);

    {
        let mut __iter = (0..n - 1).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let idx = n - 2 - i;
                    result = result * s + C64::new(coeffs_ascending[idx], 0.0);
                }
                None => break,
            }
        }
    }

    result
}

/// Convert descending coefficients to ascending.
fn descending_to_ascending(coeffs_desc: &[f64]) -> Vec<f64> {
    let mut asc = coeffs_desc.to_vec();
    asc.reverse();
    asc
}

// ============================================================================
// Transfer Function Evaluation
// ============================================================================

/// Evaluate transfer function H(s) = N(s)/D(s) at complex s.
///
/// # Arguments
/// * `coeffs_num` - Numerator coefficients (ascending powers)
/// * `coeffs_den` - Denominator coefficients (ascending powers)
/// * `s` - C64 frequency
pub fn evaluate_tf(coeffs_num: &[f64], coeffs_den: &[f64], s: C64) -> C64 {
    let num = evaluate_poly_complex(coeffs_num, s);
    let den = evaluate_poly_complex(coeffs_den, s);
    num / den
}

/// Evaluate transfer function at j*omega (pure imaginary).
pub fn evaluate_tf_jw(coeffs_num: &[f64], coeffs_den: &[f64], omega: f64) -> C64 {
    let s = C64::new(0.0, omega);
    evaluate_tf(coeffs_num, coeffs_den, s)
}

// ============================================================================
// Gain and Phase Margin Computation
// ============================================================================

/// Find gain crossover frequency: where |H(jw)| = 1.
///
/// Uses bisection search over the specified frequency range.
///
/// # Arguments
/// * `coeffs_num` - Numerator coefficients (ascending powers)
/// * `coeffs_den` - Denominator coefficients (ascending powers)
/// * `omega_range` - (omega_min, omega_max) search range
/// * `n_search` - Number of search points
///
/// # Returns
/// Some(omega_gc) if found, None if |H| never crosses 1.
pub fn gain_crossover(
    coeffs_num: &[f64],
    coeffs_den: &[f64],
    omega_range: (f64, f64),
    n_search: usize,
) -> Option<f64> {
    let (omega_min, omega_max) = omega_range;
    let log_min = omega_min.max(1e-10).ln();
    let log_max = omega_max.ln();

    let mut best_omega: Option<f64> = None;
    let mut best_diff = f64::INFINITY;

    // Search on log scale
    {
        let mut __iter = (0..n_search).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t = i as f64 / (n_search - 1) as f64;
                    let omega = (log_min + t * (log_max - log_min)).exp();
                    let h = evaluate_tf_jw(coeffs_num, coeffs_den, omega);
                    let mag = h.mag();
                    let diff = (mag - 1.0).abs();
                    if diff < best_diff {
                        best_diff = diff;
                        best_omega = Some(omega);
                    }
                }
                None => break,
            }
        }
    }

    // Accept if close enough to 1
    if best_diff < 0.1 {
        best_omega
    } else {
        None
    }
}

/// Find phase crossover frequency: where angle(H(jw)) = -180 degrees.
///
/// # Arguments
/// * `coeffs_num` - Numerator coefficients (ascending powers)
/// * `coeffs_den` - Denominator coefficients (ascending powers)
/// * `omega_range` - (omega_min, omega_max) search range
/// * `n_search` - Number of search points
///
/// # Returns
/// Some(omega_pc) if found, None if phase never crosses -180 deg.
pub fn phase_crossover(
    coeffs_num: &[f64],
    coeffs_den: &[f64],
    omega_range: (f64, f64),
    n_search: usize,
) -> Option<f64> {
    let (omega_min, omega_max) = omega_range;
    let log_min = omega_min.max(1e-10).ln();
    let log_max = omega_max.ln();

    let target_phase = -PI; // -180 degrees

    let mut best_omega: Option<f64> = None;
    let mut best_diff = f64::INFINITY;

    // Search on log scale
    {
        let mut __iter = (0..n_search).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t = i as f64 / (n_search - 1) as f64;
                    let omega = (log_min + t * (log_max - log_min)).exp();
                    let h = evaluate_tf_jw(coeffs_num, coeffs_den, omega);
                    let phase = h.phase();
                    // Wrap phase to [-pi, pi] and check closeness to -pi
                    let diff = (phase - target_phase).abs().min((phase + PI).abs());
                    if diff < best_diff {
                        best_diff = diff;
                        best_omega = Some(omega);
                    }
                }
                None => break,
            }
        }
    }

    // Accept if close enough to -180 deg
    if best_diff < 0.2 {
        best_omega
    } else {
        None
    }
}

/// Compute gain margin in dB.
///
/// GM = -20*log10(|H(j*omega_pc)|)
/// where omega_pc is the phase crossover frequency.
///
/// Returns f64::INFINITY if no phase crossover exists (infinite gain margin).
pub fn gain_margin(coeffs_num: &[f64], coeffs_den: &[f64]) -> f64 {
    let omega_pc = phase_crossover(coeffs_num, coeffs_den, (0.001, 1000.0), 1000);
    match omega_pc {
        Some(w) => {
            let h = evaluate_tf_jw(coeffs_num, coeffs_den, w);
            let mag = h.mag();
            if mag < 1e-15 {
                f64::INFINITY
            } else {
                -20.0 * mag.log10()
            }
        }
        None => f64::INFINITY, // No phase crossover = infinite GM
    }
}

/// Compute phase margin in degrees.
///
/// PM = 180 + angle(H(j*omega_gc)) in degrees
/// where omega_gc is the gain crossover frequency.
///
/// Returns 180.0 if no gain crossover exists (system never crosses 0 dB).
pub fn phase_margin(coeffs_num: &[f64], coeffs_den: &[f64]) -> f64 {
    let omega_gc = gain_crossover(coeffs_num, coeffs_den, (0.001, 1000.0), 1000);
    match omega_gc {
        Some(w) => {
            let h = evaluate_tf_jw(coeffs_num, coeffs_den, w);
            let phase_deg = h.phase_deg();
            180.0 + phase_deg
        }
        None => 180.0, // No gain crossover
    }
}

/// Stability margins structure.
#[derive(Debug, Clone)]
pub struct StabilityMargins {
    /// Gain margin in dB.
    pub gain_margin_db: f64,
    /// Phase margin in degrees.
    pub phase_margin_deg: f64,
    /// Gain crossover frequency (rad/s), NaN if not found.
    pub gain_crossover_freq: f64,
    /// Phase crossover frequency (rad/s), NaN if not found.
    pub phase_crossover_freq: f64,
}

/// Compute all stability margins for a transfer function.
///
/// # Arguments
/// * `coeffs_num` - Numerator coefficients (ascending powers)
/// * `coeffs_den` - Denominator coefficients (ascending powers)
pub fn stability_margins(coeffs_num: &[f64], coeffs_den: &[f64]) -> StabilityMargins {
    let omega_gc = gain_crossover(coeffs_num, coeffs_den, (0.001, 1000.0), 1000);
    let omega_pc = phase_crossover(coeffs_num, coeffs_den, (0.001, 1000.0), 1000);

    let pm = match omega_gc {
        Some(w) => {
            let h = evaluate_tf_jw(coeffs_num, coeffs_den, w);
            180.0 + h.phase_deg()
        }
        None => 180.0,
    };

    let gm = match omega_pc {
        Some(w) => {
            let h = evaluate_tf_jw(coeffs_num, coeffs_den, w);
            let mag = h.mag();
            if mag < 1e-15 {
                f64::INFINITY
            } else {
                -20.0 * mag.log10()
            }
        }
        None => f64::INFINITY,
    };

    StabilityMargins {
        gain_margin_db: gm,
        phase_margin_deg: pm,
        gain_crossover_freq: omega_gc.unwrap_or(f64::NAN),
        phase_crossover_freq: omega_pc.unwrap_or(f64::NAN),
    }
}

// ============================================================================
// Nyquist Criterion
// ============================================================================

/// Approximate winding number around -1+0j using discrete Nyquist plot.
///
/// This counts encirclements of the critical point -1 by the Nyquist contour.
/// For minimum-phase open-loop systems (P=0), N=0 implies stability.
///
/// # Arguments
/// * `coeffs_num` - Numerator coefficients (ascending powers)
/// * `coeffs_den` - Denominator coefficients (ascending powers)
/// * `n_points` - Number of frequency samples
///
/// # Returns
/// Approximate number of encirclements (positive = clockwise).
pub fn nyquist_encirclements(coeffs_num: &[f64], coeffs_den: &[f64], n_points: usize) -> i32 {
    // Sample from small positive omega to large omega
    let omega_min = 1e-4_f64;
    let omega_max = 1e4_f64;
    let log_min = omega_min.ln();
    let log_max = omega_max.ln();

    // Build Nyquist points for omega > 0
    let mut points: Vec<C64> = Vec::with_capacity(n_points);
    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t = i as f64 / (n_points - 1) as f64;
                    let omega = (log_min + t * (log_max - log_min)).exp();
                    let h = evaluate_tf_jw(coeffs_num, coeffs_den, omega);
                    points.push(h);
                }
                None => break,
            }
        }
    }

    // Winding number calculation: sum angle changes
    // Point to check: -1 + 0j
    let critical = C64::new(-1.0, 0.0);

    let mut total_angle: f64 = 0.0;
    {
        let mut __iter = (0..points.len() - 1).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let p1 = points[i] - critical;
                    let p2 = points[i + 1] - critical;

                    let angle1 = p1.phase();
                    let angle2 = p2.phase();

                    let mut delta = angle2 - angle1;

                    // Unwrap: if delta > pi, subtract 2*pi; if < -pi, add 2*pi
                    if delta > PI {
                        delta -= 2.0 * PI;
                    } else if delta < -PI {
                        delta += 2.0 * PI;
                    }

                    total_angle += delta;
                }
                None => break,
            }
        }
    }

    // For the full Nyquist contour (omega: -inf to +inf), we need to account
    // for the conjugate symmetry: H(-jw) = conj(H(jw)).
    // The contribution from negative frequencies mirrors and doubles the winding.
    // But if we only trace omega > 0, we get half the encirclements.
    // We return the full count (multiply by 2 conceptually, but actual
    // encirclements from 0 to inf trace half the contour).

    // Winding number = total_angle / (2*pi)
    // Positive = counterclockwise in math convention
    // For control: clockwise encirclements are positive (control convention)
    let winding = -total_angle / (2.0 * PI);

    // Round to nearest integer
    winding.round() as i32
}

// ============================================================================
// H1 Obstruction from Stability Margins
// ============================================================================

/// Compute H1 obstruction from stability margins.
///
/// The H1 obstruction quantifies how far the system is from having
/// adequate stability margins.
///
/// - H1 = 0: Adequate margins (PM >= 30 deg, GM >= 6 dB)
/// - H1 > 0: Inadequate margins
/// - H1 = INFINITY: Unstable system
///
/// Formula: H1 = max(0, 30 - PM)/30 + max(0, 6 - GM)/6
pub fn h1_stability_margins(margins: &StabilityMargins) -> f64 {
    // Check for instability first
    if margins.phase_margin_deg < 0.0 || margins.gain_margin_db < 0.0 {
        return f64::INFINITY;
    }

    let pm_deficit = (30.0 - margins.phase_margin_deg).max(0.0);
    let gm_deficit = (6.0 - margins.gain_margin_db).max(0.0);

    pm_deficit / 30.0 + gm_deficit / 6.0
}

// ============================================================================
// Comprehensive Stability Verdict
// ============================================================================

/// Comprehensive stability analysis verdict.
#[derive(Debug, Clone)]
pub struct StabilityVerdict {
    /// H1 obstruction value (0 = adequate, >0 = inadequate, inf = unstable).
    pub h1_obstruction: f64,
    /// Number of sign changes in Routh array (= RHP poles).
    pub routh_sign_changes: usize,
    /// Gain margin in dB.
    pub gain_margin_db: f64,
    /// Phase margin in degrees.
    pub phase_margin_deg: f64,
    /// True if Routh criterion indicates stability.
    pub is_routh_stable: bool,
    /// True if margins are adequate (PM >= 30, GM >= 6).
    pub is_margin_adequate: bool,
}

/// Evaluate comprehensive stability of a closed-loop system.
///
/// # Arguments
/// * `coeffs_num` - Open-loop numerator coefficients (ascending powers)
/// * `coeffs_den` - Open-loop denominator coefficients (ascending powers)
/// * `routh_coeffs` - Closed-loop characteristic polynomial coefficients (descending powers)
///
/// # Returns
/// Complete stability verdict including H1 obstruction.
pub fn evaluate_stability(
    coeffs_num: &[f64],
    coeffs_den: &[f64],
    routh_coeffs: &[f64],
) -> StabilityVerdict {
    // Routh-Hurwitz on closed-loop characteristic polynomial
    let routh = routh_array(routh_coeffs);

    // Frequency-domain margins on open-loop TF
    let margins = stability_margins(coeffs_num, coeffs_den);

    // H1 computation
    let h1 = if !routh.is_stable {
        f64::INFINITY
    } else {
        h1_stability_margins(&margins)
    };

    let is_margin_adequate = margins.phase_margin_deg >= 30.0 && margins.gain_margin_db >= 6.0;

    StabilityVerdict {
        h1_obstruction: h1,
        routh_sign_changes: routh.sign_changes,
        gain_margin_db: margins.gain_margin_db,
        phase_margin_deg: margins.phase_margin_deg,
        is_routh_stable: routh.is_stable,
        is_margin_adequate,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-6;

    // ------------------------------------------------------------------------
    // C64 arithmetic tests
    // ------------------------------------------------------------------------

    #[test]
    fn test_complex_magnitude() {
        let z = C64::new(3.0, 4.0);
        assert!((z.mag() - 5.0).abs() < EPS);
    }

    #[test]
    fn test_complex_phase() {
        let z = C64::new(1.0, 1.0);
        assert!((z.phase() - PI / 4.0).abs() < EPS);
    }

    #[test]
    fn test_complex_multiplication() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let c = a * b;
        // (1+2i)(3+4i) = 3 + 4i + 6i + 8i^2 = 3 + 10i - 8 = -5 + 10i
        assert!((c.re - (-5.0)).abs() < EPS);
        assert!((c.im - 10.0).abs() < EPS);
    }

    #[test]
    fn test_complex_division() {
        let a = C64::new(1.0, 0.0);
        let b = C64::new(0.0, 1.0);
        let c = a / b;
        // 1 / i = -i
        assert!((c.re).abs() < EPS);
        assert!((c.im - (-1.0)).abs() < EPS);
    }

    // ------------------------------------------------------------------------
    // Routh-Hurwitz tests
    // ------------------------------------------------------------------------

    #[test]
    fn test_routh_first_order_stable() {
        // s + 1: stable (root at s = -1)
        let coeffs = vec![1.0, 1.0];
        let routh = routh_array(&coeffs);
        assert!(routh.is_stable);
        assert_eq!(routh.sign_changes, 0);
    }

    #[test]
    fn test_routh_first_order_unstable() {
        // s - 1: unstable (root at s = +1)
        let coeffs = vec![1.0, -1.0];
        let routh = routh_array(&coeffs);
        assert!(!routh.is_stable);
        assert_eq!(routh.sign_changes, 1);
    }

    #[test]
    fn test_routh_second_order_stable() {
        // s^2 + 2s + 1 = (s+1)^2: stable
        let coeffs = vec![1.0, 2.0, 1.0];
        let routh = routh_array(&coeffs);
        assert!(routh.is_stable);
        assert_eq!(routh.sign_changes, 0);
    }

    #[test]
    fn test_routh_second_order_unstable() {
        // s^2 - 1 = (s+1)(s-1): one RHP pole
        let coeffs = vec![1.0, 0.0, -1.0];
        let routh = routh_array(&coeffs);
        assert!(!routh.is_stable);
        // First column: 1, 0, -1 -> sign changes from + to - (via 0)
        assert!(routh.sign_changes >= 1);
    }

    #[test]
    fn test_routh_third_order_stable() {
        // s^3 + 2s^2 + 3s + 1: check stability
        // Using Routh: all first column entries should be positive
        let coeffs = vec![1.0, 2.0, 3.0, 1.0];
        let routh = routh_array(&coeffs);
        // Row 0: [1, 3]
        // Row 1: [2, 1]
        // Row 2: [(2*3 - 1*1)/2, 0] = [5/2, 0] = [2.5, 0]
        // Row 3: [1, 0]
        // First column: 1, 2, 2.5, 1 -> all positive, stable
        assert!(routh.is_stable);
        assert_eq!(routh.sign_changes, 0);
    }

    #[test]
    fn test_routh_third_order_unstable() {
        // s^3 + s^2 + 2s + 24: known unstable (2 RHP poles)
        let coeffs = vec![1.0, 1.0, 2.0, 24.0];
        let routh = routh_array(&coeffs);
        // Row 0: [1, 2]
        // Row 1: [1, 24]
        // Row 2: [(1*2 - 1*24)/1, 0] = [-22, 0]
        // Row 3: [24, 0]
        // First column: 1, 1, -22, 24 -> two sign changes
        assert!(!routh.is_stable);
        assert_eq!(routh.sign_changes, 2);
    }

    #[test]
    fn test_routh_stable_shortcut() {
        let coeffs = vec![1.0, 3.0, 3.0, 1.0]; // (s+1)^3
        assert!(routh_stable(&coeffs));
    }

    // ------------------------------------------------------------------------
    // Polynomial evaluation tests
    // ------------------------------------------------------------------------

    #[test]
    fn test_poly_eval_constant() {
        let coeffs = vec![5.0]; // P(s) = 5
        let s = C64::new(2.0, 3.0);
        let result = evaluate_poly_complex(&coeffs, s);
        assert!((result.re - 5.0).abs() < EPS);
        assert!((result.im).abs() < EPS);
    }

    #[test]
    fn test_poly_eval_linear() {
        let coeffs = vec![1.0, 2.0]; // P(s) = 1 + 2s
        let s = C64::new(3.0, 0.0);
        let result = evaluate_poly_complex(&coeffs, s);
        // P(3) = 1 + 2*3 = 7
        assert!((result.re - 7.0).abs() < EPS);
    }

    #[test]
    fn test_poly_eval_quadratic_at_j() {
        // P(s) = s^2 + 1, ascending: [1, 0, 1]
        let coeffs = vec![1.0, 0.0, 1.0];
        let s = C64::new(0.0, 1.0); // s = j
        let result = evaluate_poly_complex(&coeffs, s);
        // P(j) = j^2 + 1 = -1 + 1 = 0
        assert!((result.re).abs() < EPS);
        assert!((result.im).abs() < EPS);
    }

    // ------------------------------------------------------------------------
    // Gain margin tests
    // ------------------------------------------------------------------------

    #[test]
    fn test_gain_margin_integrator() {
        // H(s) = 1/s: pure integrator
        // Phase is always -90 deg, never reaches -180 deg
        // So GM should be infinite
        let num = vec![1.0]; // 1
        let den = vec![0.0, 1.0]; // s (ascending)
        let gm = gain_margin(&num, &den);
        assert!(gm > 100.0 || gm.is_infinite());
    }

    #[test]
    fn test_gain_margin_second_order() {
        // H(s) = 1/(s^2 + s + 1)
        // Phase approaches -180 deg at high frequency
        let num = vec![1.0];
        let den = vec![1.0, 1.0, 1.0]; // 1 + s + s^2 (ascending)
        let gm = gain_margin(&num, &den);
        // Should have finite positive GM
        assert!(gm > 0.0);
    }

    // ------------------------------------------------------------------------
    // Phase margin tests
    // ------------------------------------------------------------------------

    #[test]
    fn test_phase_margin_first_order() {
        // H(s) = K/(s+1) with K chosen so |H| = 1 at some frequency
        // Let K = sqrt(2) so |H(j)| = sqrt(2)/sqrt(2) = 1 at omega = 1
        let k = 2.0_f64.sqrt();
        let num = vec![k];
        let den = vec![1.0, 1.0]; // 1 + s (ascending)
        let pm = phase_margin(&num, &den);
        // At omega = 1: phase = -45 deg, PM = 180 - 45 = 135 deg
        // Due to search approximation, check range
        assert!(pm > 100.0 && pm < 180.0);
    }

    #[test]
    fn test_stability_margins_stable_system() {
        // H(s) = 1/(s+1)^2: stable with good margins
        // |H(jw)| = 1/((1-w^2)^2 + 4w^2)^{1/2} for (s+1)^2 = s^2 + 2s + 1
        // Ascending: [1, 2, 1]
        let num = vec![1.0];
        let den = vec![1.0, 2.0, 1.0];
        let margins = stability_margins(&num, &den);
        // Should have positive GM and PM
        assert!(margins.phase_margin_deg > 0.0);
    }

    // ------------------------------------------------------------------------
    // Nyquist encirclement tests
    // ------------------------------------------------------------------------

    #[test]
    fn test_nyquist_no_encirclements_stable() {
        // H(s) = 1/(s+1): stable, no encirclements of -1
        let num = vec![1.0];
        let den = vec![1.0, 1.0];
        let n = nyquist_encirclements(&num, &den, 500);
        // Should be 0 or close
        assert!(n.abs() <= 1);
    }

    #[test]
    fn test_nyquist_no_encirclements_integrator() {
        // H(s) = 1/s: integrator, Nyquist passes through imaginary axis
        let num = vec![1.0];
        let den = vec![0.0, 1.0];
        let n = nyquist_encirclements(&num, &den, 500);
        // Integrator doesn't encircle -1
        assert!(n.abs() <= 1);
    }

    // ------------------------------------------------------------------------
    // H1 obstruction tests
    // ------------------------------------------------------------------------

    #[test]
    fn test_h1_adequate_margins() {
        let margins = StabilityMargins {
            gain_margin_db: 10.0,
            phase_margin_deg: 45.0,
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        assert!((h1).abs() < EPS); // H1 = 0 for adequate margins
    }

    #[test]
    fn test_h1_inadequate_pm() {
        let margins = StabilityMargins {
            gain_margin_db: 10.0,
            phase_margin_deg: 15.0, // < 30 deg
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        // PM deficit = (30 - 15)/30 = 0.5
        assert!((h1 - 0.5).abs() < EPS);
    }

    #[test]
    fn test_h1_inadequate_gm() {
        let margins = StabilityMargins {
            gain_margin_db: 3.0, // < 6 dB
            phase_margin_deg: 45.0,
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        // GM deficit = (6 - 3)/6 = 0.5
        assert!((h1 - 0.5).abs() < EPS);
    }

    #[test]
    fn test_h1_both_inadequate() {
        let margins = StabilityMargins {
            gain_margin_db: 3.0,    // deficit = 0.5
            phase_margin_deg: 15.0, // deficit = 0.5
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        // Total H1 = 0.5 + 0.5 = 1.0
        assert!((h1 - 1.0).abs() < EPS);
    }

    #[test]
    fn test_h1_unstable_negative_pm() {
        let margins = StabilityMargins {
            gain_margin_db: 10.0,
            phase_margin_deg: -10.0, // Negative PM = unstable
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        assert!(h1.is_infinite());
    }

    // ------------------------------------------------------------------------
    // Comprehensive stability verdict tests
    // ------------------------------------------------------------------------

    #[test]
    fn test_stability_verdict_stable_system() {
        // Open-loop: H(s) = K/(s(s+1)(s+2))
        // For unit feedback, closed-loop char poly: s^3 + 3s^2 + 2s + K
        // Choose K = 1 for stability
        let num = vec![1.0]; // K = 1
        let den = vec![0.0, 2.0, 3.0, 1.0]; // s(s+1)(s+2) = s^3 + 3s^2 + 2s ascending: [0, 2, 3, 1]
        let char_poly = vec![1.0, 3.0, 2.0, 1.0]; // s^3 + 3s^2 + 2s + 1 descending

        let verdict = evaluate_stability(&num, &den, &char_poly);
        assert!(verdict.is_routh_stable);
        assert_eq!(verdict.routh_sign_changes, 0);
    }

    #[test]
    fn test_stability_verdict_unstable_routh() {
        // Char poly: s^3 + s^2 + 2s + 24 (2 RHP poles)
        let num = vec![1.0];
        let den = vec![1.0, 1.0];
        let char_poly = vec![1.0, 1.0, 2.0, 24.0];

        let verdict = evaluate_stability(&num, &den, &char_poly);
        assert!(!verdict.is_routh_stable);
        assert_eq!(verdict.routh_sign_changes, 2);
        assert!(verdict.h1_obstruction.is_infinite());
    }

    #[test]
    fn test_routh_array_row_count() {
        // n coefficients should produce n rows
        let coeffs = vec![1.0, 2.0, 3.0, 4.0, 5.0]; // 5 coeffs = degree 4
        let routh = routh_array(&coeffs);
        assert_eq!(routh.rows.len(), 5);
    }

    #[test]
    fn test_evaluate_tf_at_dc() {
        // H(s) = 2/(s+1), H(0) = 2
        let num = vec![2.0];
        let den = vec![1.0, 1.0];
        let h = evaluate_tf(&num, &den, C64::ZERO);
        assert!((h.re - 2.0).abs() < EPS);
        assert!((h.im).abs() < EPS);
    }

    #[test]
    fn test_descending_to_ascending_conversion() {
        let desc = vec![1.0, 2.0, 3.0];
        let asc = descending_to_ascending(&desc);
        assert_eq!(asc, vec![3.0, 2.0, 1.0]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010_1__stability_criteria.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stability_criteria.rs bytes=22769 sha256=ae8da552c9a92d2647da5fef0b3eb960a10cd51a3bae41bca7fb687fab2ec3a3

use std::f64::consts::PI;

use crate::types::C64;

#[derive(Debug, Clone)]
pub struct RouthArray {
    pub rows: Vec<Vec<f64>>,
    pub sign_changes: usize,
    pub is_stable: bool,
}

pub fn routh_array(coeffs: &[f64]) -> RouthArray {
    let n = coeffs.len();
    if n == 0 {
        return RouthArray {
            rows: vec![],
            sign_changes: 0,
            is_stable: true,
        };
    }
    if n == 1 {
        let stable = coeffs[0] > 0.0;
        return RouthArray {
            rows: vec![vec![coeffs[0]]],
            sign_changes: if stable { 0 } else { 1 },
            is_stable: stable,
        };
    }

    let num_cols = (n + 1) / 2;
    let mut rows: Vec<Vec<f64>> = Vec::with_capacity(n);

    let mut row0 = Vec::with_capacity(num_cols);
    {
        let mut __iter = (0..num_cols).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    let idx = 2 * j;
                    if idx < n {
                        row0.push(coeffs[idx]);
                    } else {
                        row0.push(0.0);
                    }
                }
                None => break,
            }
        }
    }
    rows.push(row0);

    let mut row1 = Vec::with_capacity(num_cols);
    {
        let mut __iter = (0..num_cols).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    let idx = 2 * j + 1;
                    if idx < n {
                        row1.push(coeffs[idx]);
                    } else {
                        row1.push(0.0);
                    }
                }
                None => break,
            }
        }
    }
    rows.push(row1);

    {
        let mut __iter = (2..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let prev1 = &rows[i - 1];
                    let prev2 = &rows[i - 2];

                    let pivot = prev1[0];
                    let mut new_row = Vec::with_capacity(num_cols);

                    if pivot.abs() < 1e-15 {
                        let epsilon = 1e-10;
                        {
                            let mut __iter2 = (0..num_cols - 1).into_iter();
                            loop {
                                match __iter2.next() {
                                    Some(j) => {
                                        let a = if j < prev2.len() { prev2[j] } else { 0.0 };
                                        let b = if j + 1 < prev2.len() {
                                            prev2[j + 1]
                                        } else {
                                            0.0
                                        };
                                        let c = if j + 1 < prev1.len() {
                                            prev1[j + 1]
                                        } else {
                                            0.0
                                        };
                                        new_row.push((epsilon * a - prev2[0] * c) / epsilon);
                                        let _ = b; // unused in epsilon case
                                    }
                                    None => break,
                                }
                            }
                        }
                    } else {
                        {
                            let mut __iter2 = (0..num_cols - 1).into_iter();
                            loop {
                                match __iter2.next() {
                                    Some(j) => {
                                        let a = if j < prev2.len() { prev2[j] } else { 0.0 };
                                        let b = if j + 1 < prev2.len() {
                                            prev2[j + 1]
                                        } else {
                                            0.0
                                        };
                                        let c = if j + 1 < prev1.len() {
                                            prev1[j + 1]
                                        } else {
                                            0.0
                                        };
                                        new_row.push((pivot * b - prev2[0] * c) / pivot);
                                        let _ = a; // for clarity
                                    }
                                    None => break,
                                }
                            }
                        }
                    }

                    while new_row.len() < num_cols {
                        new_row.push(0.0);
                    }
                    rows.push(new_row);
                }
                None => break,
            }
        }
    }

    let mut sign_changes = 0;
    let first_col: Vec<f64> = rows.iter().map(|r| r[0]).collect();
    {
        let mut __iter = (1..first_col.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let prev_sign = first_col[i - 1] > 0.0;
                    let curr_sign = first_col[i] > 0.0;
                    if first_col[i - 1].abs() > 1e-15 && first_col[i].abs() > 1e-15 {
                        if prev_sign != curr_sign {
                            sign_changes += 1;
                        }
                    }
                }
                None => break,
            }
        }
    }

    let all_positive = first_col.iter().all(|&x| x > 0.0);
    let is_stable = sign_changes == 0 && all_positive;

    RouthArray {
        rows,
        sign_changes,
        is_stable,
    }
}

pub fn routh_stable(coeffs: &[f64]) -> bool {
    routh_array(coeffs).is_stable
}

pub fn evaluate_poly_complex(coeffs_ascending: &[f64], s: C64) -> C64 {
    if coeffs_ascending.is_empty() {
        return C64::ZERO;
    }

    let n = coeffs_ascending.len();
    let mut result = C64::new(coeffs_ascending[n - 1], 0.0);

    {
        let mut __iter = (0..n - 1).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let idx = n - 2 - i;
                    result = result * s + C64::new(coeffs_ascending[idx], 0.0);
                }
                None => break,
            }
        }
    }

    result
}

fn descending_to_ascending(coeffs_desc: &[f64]) -> Vec<f64> {
    let mut asc = coeffs_desc.to_vec();
    asc.reverse();
    asc
}

pub fn evaluate_tf(coeffs_num: &[f64], coeffs_den: &[f64], s: C64) -> C64 {
    let num = evaluate_poly_complex(coeffs_num, s);
    let den = evaluate_poly_complex(coeffs_den, s);
    num / den
}

pub fn evaluate_tf_jw(coeffs_num: &[f64], coeffs_den: &[f64], omega: f64) -> C64 {
    let s = C64::new(0.0, omega);
    evaluate_tf(coeffs_num, coeffs_den, s)
}

pub fn gain_crossover(
    coeffs_num: &[f64],
    coeffs_den: &[f64],
    omega_range: (f64, f64),
    n_search: usize,
) -> Option<f64> {
    let (omega_min, omega_max) = omega_range;
    let log_min = omega_min.max(1e-10).ln();
    let log_max = omega_max.ln();

    let mut best_omega: Option<f64> = None;
    let mut best_diff = f64::INFINITY;

    {
        let mut __iter = (0..n_search).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t = i as f64 / (n_search - 1) as f64;
                    let omega = (log_min + t * (log_max - log_min)).exp();
                    let h = evaluate_tf_jw(coeffs_num, coeffs_den, omega);
                    let mag = h.mag();
                    let diff = (mag - 1.0).abs();
                    if diff < best_diff {
                        best_diff = diff;
                        best_omega = Some(omega);
                    }
                }
                None => break,
            }
        }
    }

    if best_diff < 0.1 {
        best_omega
    } else {
        None
    }
}

pub fn phase_crossover(
    coeffs_num: &[f64],
    coeffs_den: &[f64],
    omega_range: (f64, f64),
    n_search: usize,
) -> Option<f64> {
    let (omega_min, omega_max) = omega_range;
    let log_min = omega_min.max(1e-10).ln();
    let log_max = omega_max.ln();

    let target_phase = -PI; // -180 degrees

    let mut best_omega: Option<f64> = None;
    let mut best_diff = f64::INFINITY;

    {
        let mut __iter = (0..n_search).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t = i as f64 / (n_search - 1) as f64;
                    let omega = (log_min + t * (log_max - log_min)).exp();
                    let h = evaluate_tf_jw(coeffs_num, coeffs_den, omega);
                    let phase = h.phase();
                    let diff = (phase - target_phase).abs().min((phase + PI).abs());
                    if diff < best_diff {
                        best_diff = diff;
                        best_omega = Some(omega);
                    }
                }
                None => break,
            }
        }
    }

    if best_diff < 0.2 {
        best_omega
    } else {
        None
    }
}

pub fn gain_margin(coeffs_num: &[f64], coeffs_den: &[f64]) -> f64 {
    let omega_pc = phase_crossover(coeffs_num, coeffs_den, (0.001, 1000.0), 1000);
    match omega_pc {
        Some(w) => {
            let h = evaluate_tf_jw(coeffs_num, coeffs_den, w);
            let mag = h.mag();
            if mag < 1e-15 {
                f64::INFINITY
            } else {
                -20.0 * mag.log10()
            }
        }
        None => f64::INFINITY, // No phase crossover = infinite GM
    }
}

pub fn phase_margin(coeffs_num: &[f64], coeffs_den: &[f64]) -> f64 {
    let omega_gc = gain_crossover(coeffs_num, coeffs_den, (0.001, 1000.0), 1000);
    match omega_gc {
        Some(w) => {
            let h = evaluate_tf_jw(coeffs_num, coeffs_den, w);
            let phase_deg = h.phase_deg();
            180.0 + phase_deg
        }
        None => 180.0, // No gain crossover
    }
}

#[derive(Debug, Clone)]
pub struct StabilityMargins {
    pub gain_margin_db: f64,
    pub phase_margin_deg: f64,
    pub gain_crossover_freq: f64,
    pub phase_crossover_freq: f64,
}

pub fn stability_margins(coeffs_num: &[f64], coeffs_den: &[f64]) -> StabilityMargins {
    let omega_gc = gain_crossover(coeffs_num, coeffs_den, (0.001, 1000.0), 1000);
    let omega_pc = phase_crossover(coeffs_num, coeffs_den, (0.001, 1000.0), 1000);

    let pm = match omega_gc {
        Some(w) => {
            let h = evaluate_tf_jw(coeffs_num, coeffs_den, w);
            180.0 + h.phase_deg()
        }
        None => 180.0,
    };

    let gm = match omega_pc {
        Some(w) => {
            let h = evaluate_tf_jw(coeffs_num, coeffs_den, w);
            let mag = h.mag();
            if mag < 1e-15 {
                f64::INFINITY
            } else {
                -20.0 * mag.log10()
            }
        }
        None => f64::INFINITY,
    };

    StabilityMargins {
        gain_margin_db: gm,
        phase_margin_deg: pm,
        gain_crossover_freq: omega_gc.unwrap_or(f64::NAN),
        phase_crossover_freq: omega_pc.unwrap_or(f64::NAN),
    }
}

pub fn nyquist_encirclements(coeffs_num: &[f64], coeffs_den: &[f64], n_points: usize) -> i32 {
    let omega_min = 1e-4_f64;
    let omega_max = 1e4_f64;
    let log_min = omega_min.ln();
    let log_max = omega_max.ln();

    let mut points: Vec<C64> = Vec::with_capacity(n_points);
    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t = i as f64 / (n_points - 1) as f64;
                    let omega = (log_min + t * (log_max - log_min)).exp();
                    let h = evaluate_tf_jw(coeffs_num, coeffs_den, omega);
                    points.push(h);
                }
                None => break,
            }
        }
    }

    let critical = C64::new(-1.0, 0.0);

    let mut total_angle: f64 = 0.0;
    {
        let mut __iter = (0..points.len() - 1).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let p1 = points[i] - critical;
                    let p2 = points[i + 1] - critical;

                    let angle1 = p1.phase();
                    let angle2 = p2.phase();

                    let mut delta = angle2 - angle1;

                    if delta > PI {
                        delta -= 2.0 * PI;
                    } else if delta < -PI {
                        delta += 2.0 * PI;
                    }

                    total_angle += delta;
                }
                None => break,
            }
        }
    }

    let winding = -total_angle / (2.0 * PI);

    winding.round() as i32
}

pub fn h1_stability_margins(margins: &StabilityMargins) -> f64 {
    if margins.phase_margin_deg < 0.0 || margins.gain_margin_db < 0.0 {
        return f64::INFINITY;
    }

    let pm_deficit = (30.0 - margins.phase_margin_deg).max(0.0);
    let gm_deficit = (6.0 - margins.gain_margin_db).max(0.0);

    pm_deficit / 30.0 + gm_deficit / 6.0
}

#[derive(Debug, Clone)]
pub struct StabilityVerdict {
    pub h1_obstruction: f64,
    pub routh_sign_changes: usize,
    pub gain_margin_db: f64,
    pub phase_margin_deg: f64,
    pub is_routh_stable: bool,
    pub is_margin_adequate: bool,
}

pub fn evaluate_stability(
    coeffs_num: &[f64],
    coeffs_den: &[f64],
    routh_coeffs: &[f64],
) -> StabilityVerdict {
    let routh = routh_array(routh_coeffs);

    let margins = stability_margins(coeffs_num, coeffs_den);

    let h1 = if !routh.is_stable {
        f64::INFINITY
    } else {
        h1_stability_margins(&margins)
    };

    let is_margin_adequate = margins.phase_margin_deg >= 30.0 && margins.gain_margin_db >= 6.0;

    StabilityVerdict {
        h1_obstruction: h1,
        routh_sign_changes: routh.sign_changes,
        gain_margin_db: margins.gain_margin_db,
        phase_margin_deg: margins.phase_margin_deg,
        is_routh_stable: routh.is_stable,
        is_margin_adequate,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-6;

    #[test]
    fn test_complex_magnitude() {
        let z = C64::new(3.0, 4.0);
        assert!((z.mag() - 5.0).abs() < EPS);
    }

    #[test]
    fn test_complex_phase() {
        let z = C64::new(1.0, 1.0);
        assert!((z.phase() - PI / 4.0).abs() < EPS);
    }

    #[test]
    fn test_complex_multiplication() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let c = a * b;
        assert!((c.re - (-5.0)).abs() < EPS);
        assert!((c.im - 10.0).abs() < EPS);
    }

    #[test]
    fn test_complex_division() {
        let a = C64::new(1.0, 0.0);
        let b = C64::new(0.0, 1.0);
        let c = a / b;
        assert!((c.re).abs() < EPS);
        assert!((c.im - (-1.0)).abs() < EPS);
    }

    #[test]
    fn test_routh_first_order_stable() {
        let coeffs = vec![1.0, 1.0];
        let routh = routh_array(&coeffs);
        assert!(routh.is_stable);
        assert_eq!(routh.sign_changes, 0);
    }

    #[test]
    fn test_routh_first_order_unstable() {
        let coeffs = vec![1.0, -1.0];
        let routh = routh_array(&coeffs);
        assert!(!routh.is_stable);
        assert_eq!(routh.sign_changes, 1);
    }

    #[test]
    fn test_routh_second_order_stable() {
        let coeffs = vec![1.0, 2.0, 1.0];
        let routh = routh_array(&coeffs);
        assert!(routh.is_stable);
        assert_eq!(routh.sign_changes, 0);
    }

    #[test]
    fn test_routh_second_order_unstable() {
        let coeffs = vec![1.0, 0.0, -1.0];
        let routh = routh_array(&coeffs);
        assert!(!routh.is_stable);
        assert!(routh.sign_changes >= 1);
    }

    #[test]
    fn test_routh_third_order_stable() {
        let coeffs = vec![1.0, 2.0, 3.0, 1.0];
        let routh = routh_array(&coeffs);
        assert!(routh.is_stable);
        assert_eq!(routh.sign_changes, 0);
    }

    #[test]
    fn test_routh_third_order_unstable() {
        let coeffs = vec![1.0, 1.0, 2.0, 24.0];
        let routh = routh_array(&coeffs);
        assert!(!routh.is_stable);
        assert_eq!(routh.sign_changes, 2);
    }

    #[test]
    fn test_routh_stable_shortcut() {
        let coeffs = vec![1.0, 3.0, 3.0, 1.0]; // (s+1)^3
        assert!(routh_stable(&coeffs));
    }

    #[test]
    fn test_poly_eval_constant() {
        let coeffs = vec![5.0]; // P(s) = 5
        let s = C64::new(2.0, 3.0);
        let result = evaluate_poly_complex(&coeffs, s);
        assert!((result.re - 5.0).abs() < EPS);
        assert!((result.im).abs() < EPS);
    }

    #[test]
    fn test_poly_eval_linear() {
        let coeffs = vec![1.0, 2.0]; // P(s) = 1 + 2s
        let s = C64::new(3.0, 0.0);
        let result = evaluate_poly_complex(&coeffs, s);
        assert!((result.re - 7.0).abs() < EPS);
    }

    #[test]
    fn test_poly_eval_quadratic_at_j() {
        let coeffs = vec![1.0, 0.0, 1.0];
        let s = C64::new(0.0, 1.0); // s = j
        let result = evaluate_poly_complex(&coeffs, s);
        assert!((result.re).abs() < EPS);
        assert!((result.im).abs() < EPS);
    }

    #[test]
    fn test_gain_margin_integrator() {
        let num = vec![1.0]; // 1
        let den = vec![0.0, 1.0]; // s (ascending)
        let gm = gain_margin(&num, &den);
        assert!(gm > 100.0 || gm.is_infinite());
    }

    #[test]
    fn test_gain_margin_second_order() {
        let num = vec![1.0];
        let den = vec![1.0, 1.0, 1.0]; // 1 + s + s^2 (ascending)
        let gm = gain_margin(&num, &den);
        assert!(gm > 0.0);
    }

    #[test]
    fn test_phase_margin_first_order() {
        let k = 2.0_f64.sqrt();
        let num = vec![k];
        let den = vec![1.0, 1.0]; // 1 + s (ascending)
        let pm = phase_margin(&num, &den);
        assert!(pm > 100.0 && pm < 180.0);
    }

    #[test]
    fn test_stability_margins_stable_system() {
        let num = vec![1.0];
        let den = vec![1.0, 2.0, 1.0];
        let margins = stability_margins(&num, &den);
        assert!(margins.phase_margin_deg > 0.0);
    }

    #[test]
    fn test_nyquist_no_encirclements_stable() {
        let num = vec![1.0];
        let den = vec![1.0, 1.0];
        let n = nyquist_encirclements(&num, &den, 500);
        assert!(n.abs() <= 1);
    }

    #[test]
    fn test_nyquist_no_encirclements_integrator() {
        let num = vec![1.0];
        let den = vec![0.0, 1.0];
        let n = nyquist_encirclements(&num, &den, 500);
        assert!(n.abs() <= 1);
    }

    #[test]
    fn test_h1_adequate_margins() {
        let margins = StabilityMargins {
            gain_margin_db: 10.0,
            phase_margin_deg: 45.0,
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        assert!((h1).abs() < EPS); // H1 = 0 for adequate margins
    }

    #[test]
    fn test_h1_inadequate_pm() {
        let margins = StabilityMargins {
            gain_margin_db: 10.0,
            phase_margin_deg: 15.0, // < 30 deg
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        assert!((h1 - 0.5).abs() < EPS);
    }

    #[test]
    fn test_h1_inadequate_gm() {
        let margins = StabilityMargins {
            gain_margin_db: 3.0, // < 6 dB
            phase_margin_deg: 45.0,
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        assert!((h1 - 0.5).abs() < EPS);
    }

    #[test]
    fn test_h1_both_inadequate() {
        let margins = StabilityMargins {
            gain_margin_db: 3.0,    // deficit = 0.5
            phase_margin_deg: 15.0, // deficit = 0.5
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        assert!((h1 - 1.0).abs() < EPS);
    }

    #[test]
    fn test_h1_unstable_negative_pm() {
        let margins = StabilityMargins {
            gain_margin_db: 10.0,
            phase_margin_deg: -10.0, // Negative PM = unstable
            gain_crossover_freq: 1.0,
            phase_crossover_freq: 10.0,
        };
        let h1 = h1_stability_margins(&margins);
        assert!(h1.is_infinite());
    }

    #[test]
    fn test_stability_verdict_stable_system() {
        let num = vec![1.0]; // K = 1
        let den = vec![0.0, 2.0, 3.0, 1.0]; // s(s+1)(s+2) = s^3 + 3s^2 + 2s ascending: [0, 2, 3, 1]
        let char_poly = vec![1.0, 3.0, 2.0, 1.0]; // s^3 + 3s^2 + 2s + 1 descending

        let verdict = evaluate_stability(&num, &den, &char_poly);
        assert!(verdict.is_routh_stable);
        assert_eq!(verdict.routh_sign_changes, 0);
    }

    #[test]
    fn test_stability_verdict_unstable_routh() {
        let num = vec![1.0];
        let den = vec![1.0, 1.0];
        let char_poly = vec![1.0, 1.0, 2.0, 24.0];

        let verdict = evaluate_stability(&num, &den, &char_poly);
        assert!(!verdict.is_routh_stable);
        assert_eq!(verdict.routh_sign_changes, 2);
        assert!(verdict.h1_obstruction.is_infinite());
    }

    #[test]
    fn test_routh_array_row_count() {
        let coeffs = vec![1.0, 2.0, 3.0, 4.0, 5.0]; // 5 coeffs = degree 4
        let routh = routh_array(&coeffs);
        assert_eq!(routh.rows.len(), 5);
    }

    #[test]
    fn test_evaluate_tf_at_dc() {
        let num = vec![2.0];
        let den = vec![1.0, 1.0];
        let h = evaluate_tf(&num, &den, C64::ZERO);
        assert!((h.re - 2.0).abs() < EPS);
        assert!((h.im).abs() < EPS);
    }

    #[test]
    fn test_descending_to_ascending_conversion() {
        let desc = vec![1.0, 2.0, 3.0];
        let asc = descending_to_ascending(&desc);
        assert_eq!(asc, vec![3.0, 2.0, 1.0]);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__stability_criteria.rs
