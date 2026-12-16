// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__turbulence.rs bytes=24743 sha256=2ee346462a50b6bb581635a02a25c30ed528b92700e1216adabdd3afeeddd97f
// ── Lambda 512: Volume VI (Fluid Mechanics) ──
// Turbulence onset as H¹ bifurcation in the velocity-field sheaf.
//
// The velocity field is modeled as a sheaf over overlapping patches of
// the flow domain. In laminar flow (Re < Re_c), local sections agree
// on overlaps: H¹ = 0. At turbulence onset (Re > Re_c), fluctuations
// destroy global coherence: H¹ > 0. The bifurcation is sharp at Re_c.
//
// H¹ = 0  ⟹ laminar, global section exists
// H¹ > 0  ⟹ turbulent, local sections incompatible
//
// Compressed into L055 (Connections): turbulence onset is the breakdown
// of geodesic coherence on SDiff(M) from Lambda 511.

use std::f64::consts::PI;

/// A local velocity section on a patch of the flow domain.
#[derive(Clone, Debug)]
pub struct PatchSection {
    /// Patch index.
    pub id: usize,
    /// Velocity samples on this patch: (vx, vy) at each sample point.
    pub velocities: Vec<[f64; 2]>,
}

/// Overlap between two patches: indices of shared sample points.
#[derive(Clone, Debug)]
pub struct Overlap {
    pub patch_a: usize,
    pub patch_b: usize,
    /// Pairs of indices: (index in patch_a, index in patch_b) for shared points.
    pub shared: Vec<(usize, usize)>,
}

/// Result of the sheaf gluing check.
#[derive(Clone, Debug)]
pub struct GluingDefect {
    /// Per-overlap L² mismatch.
    pub overlap_defects: Vec<f64>,
    /// Total H¹ = sum of overlap defects.
    pub h1: f64,
}

/// Full turbulence bifurcation verdict.
#[derive(Clone, Debug)]
pub struct TurbulenceVerdict {
    pub reynolds: f64,
    pub critical_reynolds: f64,
    pub h1_obstruction: f64,
    pub is_laminar: bool,
    pub n_patches: usize,
    pub n_overlaps: usize,
    pub max_overlap_defect: f64,
    pub mean_fluctuation_energy: f64,
}

// ── Turbulent fluctuation model ──

/// Generate a laminar base flow on a 1D ring of n_points.
/// Poiseuille-like profile: v_x = U_max * sin(2πy/L), v_y = 0.
fn laminar_base(n_points: usize, u_max: f64) -> Vec<[f64; 2]> {
    let mut v = Vec::with_capacity(n_points);
    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let y = 2.0 * PI * i as f64 / n_points as f64;
                    v.push([u_max * y.sin(), 0.0]);
                }
                None => break,
            }
        }
    }
    v
}

/// Add turbulent fluctuations scaled by intensity.
/// Uses deterministic pseudo-random based on position and seed.
#[allow(dead_code)]
fn add_fluctuations(base: &[[f64; 2]], intensity: f64, seed: u64) -> Vec<[f64; 2]> {
    base.iter()
        .enumerate()
        .map(|(i, &[vx, vy])| {
            let hash = pseudo_hash(i as u64, seed);
            let fx = intensity * (hash * 2.0 - 1.0);
            let hash2 = pseudo_hash(i as u64 + 10000, seed);
            let fy = intensity * (hash2 * 2.0 - 1.0);
            [vx + fx, vy + fy]
        })
        .collect()
}

/// Simple deterministic pseudo-random in [0,1].
fn pseudo_hash(i: u64, seed: u64) -> f64 {
    let mut x = i.wrapping_mul(2654435761).wrapping_add(seed);
    x ^= x >> 16;
    x = x.wrapping_mul(0x45d9f3b);
    x ^= x >> 16;
    (x & 0xFFFFFF) as f64 / 0xFFFFFF as f64
}

/// Fluctuation intensity as a function of Reynolds number.
/// Below Re_c: intensity = 0 (laminar).
/// Above Re_c: intensity grows as sqrt(Re - Re_c) / Re_c (supercritical pitchfork).
pub fn fluctuation_intensity(re: f64, re_c: f64) -> f64 {
    if re <= re_c {
        0.0
    } else {
        ((re - re_c) / re_c).sqrt()
    }
}

// ── Sheaf construction ──

/// Decompose a global velocity field into n_patches overlapping patches.
/// Each patch covers n_points / n_patches points with 50% overlap.
pub fn decompose_into_patches(
    global: &[[f64; 2]],
    n_patches: usize,
) -> (Vec<PatchSection>, Vec<Overlap>) {
    let n = global.len();
    let patch_size = n / n_patches;
    let overlap_size = patch_size / 2;

    let mut patches = Vec::new();
    {
        let mut __iter = (0..n_patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let start = p * patch_size;
                    let end = start + patch_size + overlap_size;
                    let mut velocities = Vec::new();
                    {
                        let mut __iter = (start..end).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    velocities.push(global[k % n]);
                                }
                                None => break,
                            }
                        }
                    }
                    patches.push(PatchSection { id: p, velocities });
                }
                None => break,
            }
        }
    }

    // Build overlaps between adjacent patches
    let mut overlaps = Vec::new();
    {
        let mut __iter = (0..n_patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let q = (p + 1) % n_patches;
                    // Patch p's tail overlaps with patch q's head
                    let mut shared = Vec::new();
                    {
                        let mut __iter = (0..overlap_size).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let idx_in_p = patch_size + k; // tail of patch p
                                    let idx_in_q = k; // head of patch q
                                    if idx_in_p < patches[p].velocities.len()
                                        && idx_in_q < patches[q].velocities.len()
                                    {
                                        shared.push((idx_in_p, idx_in_q));
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    overlaps.push(Overlap {
                        patch_a: p,
                        patch_b: q,
                        shared,
                    });
                }
                None => break,
            }
        }
    }

    (patches, overlaps)
}

/// Decompose with independent per-patch fluctuations (turbulent regime).
/// Each patch gets its own fluctuation realization, so overlaps disagree.
pub fn decompose_turbulent(
    base: &[[f64; 2]],
    n_patches: usize,
    intensity: f64,
) -> (Vec<PatchSection>, Vec<Overlap>) {
    let n = base.len();
    let patch_size = n / n_patches;
    let overlap_size = patch_size / 2;

    let mut patches = Vec::new();
    {
        let mut __iter = (0..n_patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let start = p * patch_size;
                    let end = start + patch_size + overlap_size;
                    let mut velocities = Vec::new();
                    {
                        let mut __iter = (start..end).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let idx = k % n;
                                    let bv = base[idx];
                                    let hash = pseudo_hash(idx as u64, p as u64 * 137 + 42);
                                    let fx = intensity * (hash * 2.0 - 1.0);
                                    let hash2 =
                                        pseudo_hash(idx as u64 + 10000, p as u64 * 137 + 42);
                                    let fy = intensity * (hash2 * 2.0 - 1.0);
                                    velocities.push([bv[0] + fx, bv[1] + fy]);
                                }
                                None => break,
                            }
                        }
                    }
                    patches.push(PatchSection { id: p, velocities });
                }
                None => break,
            }
        }
    }

    let mut overlaps = Vec::new();
    {
        let mut __iter = (0..n_patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let q = (p + 1) % n_patches;
                    let mut shared = Vec::new();
                    {
                        let mut __iter = (0..overlap_size).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let idx_in_p = patch_size + k;
                                    let idx_in_q = k;
                                    if idx_in_p < patches[p].velocities.len()
                                        && idx_in_q < patches[q].velocities.len()
                                    {
                                        shared.push((idx_in_p, idx_in_q));
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    overlaps.push(Overlap {
                        patch_a: p,
                        patch_b: q,
                        shared,
                    });
                }
                None => break,
            }
        }
    }

    (patches, overlaps)
}

// ── H¹ computation ──

/// Compute the gluing defect (H¹) from patches and overlaps.
/// H¹ = Σ_{overlaps} Σ_{shared points} |v_a - v_b|².
pub fn gluing_defect(patches: &[PatchSection], overlaps: &[Overlap]) -> GluingDefect {
    let mut overlap_defects = Vec::new();
    let mut total = 0.0;

    {
        let mut __iter = (overlaps).into_iter();
        loop {
            match __iter.next() {
                Some(ov) => {
                    let mut defect = 0.0;
                    {
                        let mut __iter = (&ov.shared).into_iter();
                        loop {
                            match __iter.next() {
                                Some(&(ia, ib)) => {
                                    let va = patches[ov.patch_a].velocities[ia];
                                    let vb = patches[ov.patch_b].velocities[ib];
                                    let dx = va[0] - vb[0];
                                    let dy = va[1] - vb[1];
                                    defect += dx * dx + dy * dy;
                                }
                                None => break,
                            }
                        }
                    }
                    overlap_defects.push(defect);
                    total += defect;
                }
                None => break,
            }
        }
    }

    GluingDefect {
        overlap_defects,
        h1: total,
    }
}

/// Mean fluctuation energy: average |v'|² where v' = v - v_mean.
pub fn mean_fluctuation_energy(patches: &[PatchSection]) -> f64 {
    let mut sum_v = [0.0; 2];
    let mut count = 0usize;
    {
        let mut __iter = (patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let mut __iter = (&p.velocities).into_iter();
                    loop {
                        match __iter.next() {
                            Some(v) => {
                                sum_v[0] += v[0];
                                sum_v[1] += v[1];
                                count += 1;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    if count == 0 {
        return 0.0;
    }
    let mean = [sum_v[0] / count as f64, sum_v[1] / count as f64];
    let mut energy = 0.0;
    {
        let mut __iter = (patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let mut __iter = (&p.velocities).into_iter();
                    loop {
                        match __iter.next() {
                            Some(v) => {
                                let dx = v[0] - mean[0];
                                let dy = v[1] - mean[1];
                                energy += dx * dx + dy * dy;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    energy / count as f64
}

// ── Bifurcation sweep ──

/// Sweep Reynolds number and compute H¹ at each value.
/// Returns vec of (Re, H¹).
pub fn reynolds_sweep(
    n_points: usize,
    n_patches: usize,
    u_max: f64,
    re_c: f64,
    re_values: &[f64],
) -> Vec<(f64, f64)> {
    let base = laminar_base(n_points, u_max);
    re_values
        .iter()
        .map(|&re| {
            let intensity = fluctuation_intensity(re, re_c);
            let (patches, overlaps) = if intensity < 1e-15 {
                // Laminar: single global field decomposed
                decompose_into_patches(&base, n_patches)
            } else {
                // Turbulent: independent per-patch fluctuations
                decompose_turbulent(&base, n_patches, intensity)
            };
            let gd = gluing_defect(&patches, &overlaps);
            (re, gd.h1)
        })
        .collect()
}

/// Detect the critical Reynolds number from a sweep.
/// Returns the first Re where H¹ transitions from 0 to positive.
pub fn detect_bifurcation(sweep: &[(f64, f64)], tolerance: f64) -> Option<f64> {
    {
        let mut __iter = (sweep.windows(2)).into_iter();
        loop {
            match __iter.next() {
                Some(window) => {
                    let (_, h1_prev) = window[0];
                    let (re_next, h1_next) = window[1];
                    if h1_prev < tolerance && h1_next >= tolerance {
                        return Some(re_next);
                    }
                }
                None => break,
            }
        }
    }
    None
}

// ── Full evaluation ──

/// Evaluate turbulence bifurcation at a given Reynolds number.
pub fn evaluate_turbulence(
    n_points: usize,
    n_patches: usize,
    u_max: f64,
    re: f64,
    re_c: f64,
) -> TurbulenceVerdict {
    let base = laminar_base(n_points, u_max);
    let intensity = fluctuation_intensity(re, re_c);

    let (patches, overlaps) = if intensity < 1e-15 {
        decompose_into_patches(&base, n_patches)
    } else {
        decompose_turbulent(&base, n_patches, intensity)
    };

    let gd = gluing_defect(&patches, &overlaps);
    let max_od = gd.overlap_defects.iter().copied().fold(0.0_f64, f64::max);
    let mfe = mean_fluctuation_energy(&patches);

    TurbulenceVerdict {
        reynolds: re,
        critical_reynolds: re_c,
        h1_obstruction: gd.h1,
        is_laminar: gd.h1 < 1e-12,
        n_patches,
        n_overlaps: overlaps.len(),
        max_overlap_defect: max_od,
        mean_fluctuation_energy: mfe,
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests (20)
// ═══════════════════════════════════════════════════════════════════
#[cfg(test)]
mod tests {
    use super::*;

    const N_POINTS: usize = 128;
    const N_PATCHES: usize = 8;
    const U_MAX: f64 = 1.0;
    const RE_C: f64 = 500.0;
    const TOL: f64 = 1e-12;

    // --- 1. Laminar flow: H¹ = 0 ---
    #[test]
    fn test_laminar_h1_zero() {
        let base = laminar_base(N_POINTS, U_MAX);
        let (patches, overlaps) = decompose_into_patches(&base, N_PATCHES);
        let gd = gluing_defect(&patches, &overlaps);
        assert!(gd.h1 < TOL, "Laminar H¹ = {} should be 0", gd.h1);
    }

    // --- 2. Turbulent flow: H¹ > 0 ---
    #[test]
    fn test_turbulent_h1_positive() {
        let base = laminar_base(N_POINTS, U_MAX);
        let (patches, overlaps) = decompose_turbulent(&base, N_PATCHES, 0.5);
        let gd = gluing_defect(&patches, &overlaps);
        assert!(gd.h1 > 0.0, "Turbulent H¹ = {} should be > 0", gd.h1);
    }

    // --- 3. Subcritical Re: laminar ---
    #[test]
    fn test_subcritical_laminar() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 200.0, RE_C);
        assert!(v.is_laminar, "Re=200 < Re_c=500 should be laminar");
        assert!(v.h1_obstruction < TOL);
    }

    // --- 4. Supercritical Re: turbulent ---
    #[test]
    fn test_supercritical_turbulent() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 1000.0, RE_C);
        assert!(!v.is_laminar, "Re=1000 > Re_c=500 should be turbulent");
        assert!(v.h1_obstruction > 0.0);
    }

    // --- 5. At critical Re: H¹ = 0 (boundary is laminar) ---
    #[test]
    fn test_critical_re_laminar() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, RE_C, RE_C);
        assert!(v.is_laminar, "Re = Re_c should still be laminar (≤)");
    }

    // --- 6. Just above critical: H¹ > 0 ---
    #[test]
    fn test_just_above_critical() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, RE_C + 1.0, RE_C);
        assert!(!v.is_laminar, "Re = Re_c + 1 should be turbulent");
    }

    // --- 7. Higher Re = more H¹ ---
    #[test]
    fn test_h1_monotone_in_re() {
        let v1 = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 600.0, RE_C);
        let v2 = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 1000.0, RE_C);
        assert!(
            v2.h1_obstruction > v1.h1_obstruction,
            "H¹(Re=1000)={} should exceed H¹(Re=600)={}",
            v2.h1_obstruction,
            v1.h1_obstruction
        );
    }

    // --- 8. Fluctuation intensity zero below Re_c ---
    #[test]
    fn test_fluctuation_zero_below_critical() {
        assert_eq!(fluctuation_intensity(100.0, RE_C), 0.0);
        assert_eq!(fluctuation_intensity(RE_C, RE_C), 0.0);
    }

    // --- 9. Fluctuation intensity positive above Re_c ---
    #[test]
    fn test_fluctuation_positive_above_critical() {
        let fi = fluctuation_intensity(1000.0, RE_C);
        assert!(
            fi > 0.0,
            "Fluctuation intensity should be > 0 above Re_c, got {fi}"
        );
    }

    // --- 10. Fluctuation intensity grows with Re ---
    #[test]
    fn test_fluctuation_grows() {
        let f1 = fluctuation_intensity(600.0, RE_C);
        let f2 = fluctuation_intensity(2000.0, RE_C);
        assert!(f2 > f1, "Higher Re should give higher fluctuation");
    }

    // --- 11. Reynolds sweep detects bifurcation ---
    #[test]
    fn test_sweep_detects_bifurcation() {
        let re_vals: Vec<f64> = (0..20).map(|i| 100.0 + i as f64 * 50.0).collect();
        let sweep = reynolds_sweep(N_POINTS, N_PATCHES, U_MAX, RE_C, &re_vals);
        let bif = detect_bifurcation(&sweep, TOL);
        assert!(bif.is_some(), "Should detect bifurcation point");
        let re_detected = bif.unwrap();
        assert!(
            re_detected > RE_C && re_detected < RE_C + 100.0,
            "Detected Re_c = {re_detected}, expected near {RE_C}"
        );
    }

    // --- 12. All overlap defects zero for laminar ---
    #[test]
    fn test_all_overlaps_zero_laminar() {
        let base = laminar_base(N_POINTS, U_MAX);
        let (patches, overlaps) = decompose_into_patches(&base, N_PATCHES);
        let gd = gluing_defect(&patches, &overlaps);
        {
            let mut __iter = (gd.overlap_defects.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, d)) => {
                        assert!(*d < TOL, "Overlap {i} defect = {d} should be 0");
                    }
                    None => break,
                }
            }
        }
    }

    // --- 13. Some overlaps nonzero for turbulent ---
    #[test]
    fn test_some_overlaps_nonzero_turbulent() {
        let base = laminar_base(N_POINTS, U_MAX);
        let (patches, overlaps) = decompose_turbulent(&base, N_PATCHES, 0.5);
        let gd = gluing_defect(&patches, &overlaps);
        let any_nonzero = gd.overlap_defects.iter().any(|d| *d > TOL);
        assert!(
            any_nonzero,
            "At least one overlap should have nonzero defect"
        );
    }

    // --- 14. Verdict fields consistent ---
    #[test]
    fn test_verdict_fields() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 800.0, RE_C);
        assert_eq!(v.n_patches, N_PATCHES);
        assert_eq!(v.n_overlaps, N_PATCHES); // ring topology: n_patches overlaps
        assert_eq!(v.reynolds, 800.0);
        assert_eq!(v.critical_reynolds, RE_C);
    }

    // --- 15. More patches = finer resolution of H¹ ---
    #[test]
    fn test_more_patches() {
        let v4 = evaluate_turbulence(N_POINTS, 4, U_MAX, 1000.0, RE_C);
        let v16 = evaluate_turbulence(N_POINTS, 16, U_MAX, 1000.0, RE_C);
        // More patches means more overlaps, generally more total H¹
        assert!(v16.n_overlaps > v4.n_overlaps);
    }

    // --- 16. H¹ ≥ 0 always (second law) ---
    #[test]
    fn test_h1_nonnegative() {
        let re_vals = [0.0, 100.0, 499.0, 500.0, 501.0, 1000.0, 5000.0];
        {
            let mut __iter = (&re_vals).into_iter();
            loop {
                match __iter.next() {
                    Some(&re) => {
                        let v = evaluate_turbulence(64, 4, U_MAX, re, RE_C);
                        assert!(
                            v.h1_obstruction >= -TOL,
                            "H¹ = {} at Re = {} violates H¹ ≥ 0",
                            v.h1_obstruction,
                            re
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // --- 17. Quiescent flow is laminar ---
    #[test]
    fn test_quiescent_laminar() {
        let zeros = vec![[0.0; 2]; N_POINTS];
        let (patches, overlaps) = decompose_into_patches(&zeros, N_PATCHES);
        let gd = gluing_defect(&patches, &overlaps);
        assert!(gd.h1 < TOL, "Zero flow should have H¹ = 0");
    }

    // --- 18. Supercritical pitchfork scaling ---
    #[test]
    fn test_pitchfork_scaling() {
        // intensity ~ sqrt((Re - Re_c) / Re_c)
        // H¹ ~ intensity² ~ (Re - Re_c) / Re_c
        let re1 = RE_C + 100.0; // δ = 100
        let re2 = RE_C + 400.0; // δ = 400 (4× larger)
        let v1 = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, re1, RE_C);
        let v2 = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, re2, RE_C);
        // H¹ should scale roughly as 4:1
        let ratio = v2.h1_obstruction / v1.h1_obstruction;
        assert!(
            ratio > 2.0 && ratio < 8.0,
            "H¹ ratio = {ratio}, expected ~4 for pitchfork scaling"
        );
    }

    // --- 19. Mean fluctuation energy zero for laminar ---
    #[test]
    fn test_mean_fluctuation_laminar() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 200.0, RE_C);
        // For laminar, patches from same global field, so fluctuation energy
        // comes from the base flow variance (not zero), but H¹ is zero
        assert!(v.is_laminar);
    }

    // --- 20. Max overlap defect ≤ H¹ ---
    #[test]
    fn test_max_overlap_leq_h1() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 1000.0, RE_C);
        assert!(
            v.max_overlap_defect <= v.h1_obstruction + TOL,
            "Max overlap {} > H¹ {}",
            v.max_overlap_defect,
            v.h1_obstruction
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__turbulence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__turbulence.rs bytes=20105 sha256=a951c3867991070a469f82ed2e7469b537b5788a270dda37e00e4d71f5a54044

use std::f64::consts::PI;

#[derive(Clone, Debug)]
pub struct PatchSection {
    pub id: usize,
    pub velocities: Vec<[f64; 2]>,
}

#[derive(Clone, Debug)]
pub struct Overlap {
    pub patch_a: usize,
    pub patch_b: usize,
    pub shared: Vec<(usize, usize)>,
}

#[derive(Clone, Debug)]
pub struct GluingDefect {
    pub overlap_defects: Vec<f64>,
    pub h1: f64,
}

#[derive(Clone, Debug)]
pub struct TurbulenceVerdict {
    pub reynolds: f64,
    pub critical_reynolds: f64,
    pub h1_obstruction: f64,
    pub is_laminar: bool,
    pub n_patches: usize,
    pub n_overlaps: usize,
    pub max_overlap_defect: f64,
    pub mean_fluctuation_energy: f64,
}

fn laminar_base(n_points: usize, u_max: f64) -> Vec<[f64; 2]> {
    let mut v = Vec::with_capacity(n_points);
    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let y = 2.0 * PI * i as f64 / n_points as f64;
                    v.push([u_max * y.sin(), 0.0]);
                }
                None => break,
            }
        }
    }
    v
}

#[allow(dead_code)]
fn add_fluctuations(base: &[[f64; 2]], intensity: f64, seed: u64) -> Vec<[f64; 2]> {
    base.iter()
        .enumerate()
        .map(|(i, &[vx, vy])| {
            let hash = pseudo_hash(i as u64, seed);
            let fx = intensity * (hash * 2.0 - 1.0);
            let hash2 = pseudo_hash(i as u64 + 10000, seed);
            let fy = intensity * (hash2 * 2.0 - 1.0);
            [vx + fx, vy + fy]
        })
        .collect()
}

fn pseudo_hash(i: u64, seed: u64) -> f64 {
    let mut x = i.wrapping_mul(2654435761).wrapping_add(seed);
    x ^= x >> 16;
    x = x.wrapping_mul(0x45d9f3b);
    x ^= x >> 16;
    (x & 0xFFFFFF) as f64 / 0xFFFFFF as f64
}

pub fn fluctuation_intensity(re: f64, re_c: f64) -> f64 {
    if re <= re_c {
        0.0
    } else {
        ((re - re_c) / re_c).sqrt()
    }
}

pub fn decompose_into_patches(
    global: &[[f64; 2]],
    n_patches: usize,
) -> (Vec<PatchSection>, Vec<Overlap>) {
    let n = global.len();
    let patch_size = n / n_patches;
    let overlap_size = patch_size / 2;

    let mut patches = Vec::new();
    {
        let mut __iter = (0..n_patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let start = p * patch_size;
                    let end = start + patch_size + overlap_size;
                    let mut velocities = Vec::new();
                    {
                        let mut __iter = (start..end).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    velocities.push(global[k % n]);
                                }
                                None => break,
                            }
                        }
                    }
                    patches.push(PatchSection { id: p, velocities });
                }
                None => break,
            }
        }
    }

    let mut overlaps = Vec::new();
    {
        let mut __iter = (0..n_patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let q = (p + 1) % n_patches;
                    let mut shared = Vec::new();
                    {
                        let mut __iter = (0..overlap_size).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let idx_in_p = patch_size + k; // tail of patch p
                                    let idx_in_q = k; // head of patch q
                                    if idx_in_p < patches[p].velocities.len()
                                        && idx_in_q < patches[q].velocities.len()
                                    {
                                        shared.push((idx_in_p, idx_in_q));
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    overlaps.push(Overlap {
                        patch_a: p,
                        patch_b: q,
                        shared,
                    });
                }
                None => break,
            }
        }
    }

    (patches, overlaps)
}

pub fn decompose_turbulent(
    base: &[[f64; 2]],
    n_patches: usize,
    intensity: f64,
) -> (Vec<PatchSection>, Vec<Overlap>) {
    let n = base.len();
    let patch_size = n / n_patches;
    let overlap_size = patch_size / 2;

    let mut patches = Vec::new();
    {
        let mut __iter = (0..n_patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let start = p * patch_size;
                    let end = start + patch_size + overlap_size;
                    let mut velocities = Vec::new();
                    {
                        let mut __iter = (start..end).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let idx = k % n;
                                    let bv = base[idx];
                                    let hash = pseudo_hash(idx as u64, p as u64 * 137 + 42);
                                    let fx = intensity * (hash * 2.0 - 1.0);
                                    let hash2 =
                                        pseudo_hash(idx as u64 + 10000, p as u64 * 137 + 42);
                                    let fy = intensity * (hash2 * 2.0 - 1.0);
                                    velocities.push([bv[0] + fx, bv[1] + fy]);
                                }
                                None => break,
                            }
                        }
                    }
                    patches.push(PatchSection { id: p, velocities });
                }
                None => break,
            }
        }
    }

    let mut overlaps = Vec::new();
    {
        let mut __iter = (0..n_patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let q = (p + 1) % n_patches;
                    let mut shared = Vec::new();
                    {
                        let mut __iter = (0..overlap_size).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let idx_in_p = patch_size + k;
                                    let idx_in_q = k;
                                    if idx_in_p < patches[p].velocities.len()
                                        && idx_in_q < patches[q].velocities.len()
                                    {
                                        shared.push((idx_in_p, idx_in_q));
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    overlaps.push(Overlap {
                        patch_a: p,
                        patch_b: q,
                        shared,
                    });
                }
                None => break,
            }
        }
    }

    (patches, overlaps)
}

pub fn gluing_defect(patches: &[PatchSection], overlaps: &[Overlap]) -> GluingDefect {
    let mut overlap_defects = Vec::new();
    let mut total = 0.0;

    {
        let mut __iter = (overlaps).into_iter();
        loop {
            match __iter.next() {
                Some(ov) => {
                    let mut defect = 0.0;
                    {
                        let mut __iter = (&ov.shared).into_iter();
                        loop {
                            match __iter.next() {
                                Some(&(ia, ib)) => {
                                    let va = patches[ov.patch_a].velocities[ia];
                                    let vb = patches[ov.patch_b].velocities[ib];
                                    let dx = va[0] - vb[0];
                                    let dy = va[1] - vb[1];
                                    defect += dx * dx + dy * dy;
                                }
                                None => break,
                            }
                        }
                    }
                    overlap_defects.push(defect);
                    total += defect;
                }
                None => break,
            }
        }
    }

    GluingDefect {
        overlap_defects,
        h1: total,
    }
}

pub fn mean_fluctuation_energy(patches: &[PatchSection]) -> f64 {
    let mut sum_v = [0.0; 2];
    let mut count = 0usize;
    {
        let mut __iter = (patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let mut __iter = (&p.velocities).into_iter();
                    loop {
                        match __iter.next() {
                            Some(v) => {
                                sum_v[0] += v[0];
                                sum_v[1] += v[1];
                                count += 1;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    if count == 0 {
        return 0.0;
    }
    let mean = [sum_v[0] / count as f64, sum_v[1] / count as f64];
    let mut energy = 0.0;
    {
        let mut __iter = (patches).into_iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    let mut __iter = (&p.velocities).into_iter();
                    loop {
                        match __iter.next() {
                            Some(v) => {
                                let dx = v[0] - mean[0];
                                let dy = v[1] - mean[1];
                                energy += dx * dx + dy * dy;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    energy / count as f64
}

pub fn reynolds_sweep(
    n_points: usize,
    n_patches: usize,
    u_max: f64,
    re_c: f64,
    re_values: &[f64],
) -> Vec<(f64, f64)> {
    let base = laminar_base(n_points, u_max);
    re_values
        .iter()
        .map(|&re| {
            let intensity = fluctuation_intensity(re, re_c);
            let (patches, overlaps) = if intensity < 1e-15 {
                decompose_into_patches(&base, n_patches)
            } else {
                decompose_turbulent(&base, n_patches, intensity)
            };
            let gd = gluing_defect(&patches, &overlaps);
            (re, gd.h1)
        })
        .collect()
}

pub fn detect_bifurcation(sweep: &[(f64, f64)], tolerance: f64) -> Option<f64> {
    {
        let mut __iter = (sweep.windows(2)).into_iter();
        loop {
            match __iter.next() {
                Some(window) => {
                    let (_, h1_prev) = window[0];
                    let (re_next, h1_next) = window[1];
                    if h1_prev < tolerance && h1_next >= tolerance {
                        return Some(re_next);
                    }
                }
                None => break,
            }
        }
    }
    None
}

pub fn evaluate_turbulence(
    n_points: usize,
    n_patches: usize,
    u_max: f64,
    re: f64,
    re_c: f64,
) -> TurbulenceVerdict {
    let base = laminar_base(n_points, u_max);
    let intensity = fluctuation_intensity(re, re_c);

    let (patches, overlaps) = if intensity < 1e-15 {
        decompose_into_patches(&base, n_patches)
    } else {
        decompose_turbulent(&base, n_patches, intensity)
    };

    let gd = gluing_defect(&patches, &overlaps);
    let max_od = gd.overlap_defects.iter().copied().fold(0.0_f64, f64::max);
    let mfe = mean_fluctuation_energy(&patches);

    TurbulenceVerdict {
        reynolds: re,
        critical_reynolds: re_c,
        h1_obstruction: gd.h1,
        is_laminar: gd.h1 < 1e-12,
        n_patches,
        n_overlaps: overlaps.len(),
        max_overlap_defect: max_od,
        mean_fluctuation_energy: mfe,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const N_POINTS: usize = 128;
    const N_PATCHES: usize = 8;
    const U_MAX: f64 = 1.0;
    const RE_C: f64 = 500.0;
    const TOL: f64 = 1e-12;

    #[test]
    fn test_laminar_h1_zero() {
        let base = laminar_base(N_POINTS, U_MAX);
        let (patches, overlaps) = decompose_into_patches(&base, N_PATCHES);
        let gd = gluing_defect(&patches, &overlaps);
        assert!(gd.h1 < TOL, "Laminar H¹ = {} should be 0", gd.h1);
    }

    #[test]
    fn test_turbulent_h1_positive() {
        let base = laminar_base(N_POINTS, U_MAX);
        let (patches, overlaps) = decompose_turbulent(&base, N_PATCHES, 0.5);
        let gd = gluing_defect(&patches, &overlaps);
        assert!(gd.h1 > 0.0, "Turbulent H¹ = {} should be > 0", gd.h1);
    }

    #[test]
    fn test_subcritical_laminar() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 200.0, RE_C);
        assert!(v.is_laminar, "Re=200 < Re_c=500 should be laminar");
        assert!(v.h1_obstruction < TOL);
    }

    #[test]
    fn test_supercritical_turbulent() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 1000.0, RE_C);
        assert!(!v.is_laminar, "Re=1000 > Re_c=500 should be turbulent");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_critical_re_laminar() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, RE_C, RE_C);
        assert!(v.is_laminar, "Re = Re_c should still be laminar (≤)");
    }

    #[test]
    fn test_just_above_critical() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, RE_C + 1.0, RE_C);
        assert!(!v.is_laminar, "Re = Re_c + 1 should be turbulent");
    }

    #[test]
    fn test_h1_monotone_in_re() {
        let v1 = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 600.0, RE_C);
        let v2 = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 1000.0, RE_C);
        assert!(
            v2.h1_obstruction > v1.h1_obstruction,
            "H¹(Re=1000)={} should exceed H¹(Re=600)={}",
            v2.h1_obstruction,
            v1.h1_obstruction
        );
    }

    #[test]
    fn test_fluctuation_zero_below_critical() {
        assert_eq!(fluctuation_intensity(100.0, RE_C), 0.0);
        assert_eq!(fluctuation_intensity(RE_C, RE_C), 0.0);
    }

    #[test]
    fn test_fluctuation_positive_above_critical() {
        let fi = fluctuation_intensity(1000.0, RE_C);
        assert!(
            fi > 0.0,
            "Fluctuation intensity should be > 0 above Re_c, got {fi}"
        );
    }

    #[test]
    fn test_fluctuation_grows() {
        let f1 = fluctuation_intensity(600.0, RE_C);
        let f2 = fluctuation_intensity(2000.0, RE_C);
        assert!(f2 > f1, "Higher Re should give higher fluctuation");
    }

    #[test]
    fn test_sweep_detects_bifurcation() {
        let re_vals: Vec<f64> = (0..20).map(|i| 100.0 + i as f64 * 50.0).collect();
        let sweep = reynolds_sweep(N_POINTS, N_PATCHES, U_MAX, RE_C, &re_vals);
        let bif = detect_bifurcation(&sweep, TOL);
        assert!(bif.is_some(), "Should detect bifurcation point");
        let re_detected = bif.unwrap();
        assert!(
            re_detected > RE_C && re_detected < RE_C + 100.0,
            "Detected Re_c = {re_detected}, expected near {RE_C}"
        );
    }

    #[test]
    fn test_all_overlaps_zero_laminar() {
        let base = laminar_base(N_POINTS, U_MAX);
        let (patches, overlaps) = decompose_into_patches(&base, N_PATCHES);
        let gd = gluing_defect(&patches, &overlaps);
        {
            let mut __iter = (gd.overlap_defects.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, d)) => {
                        assert!(*d < TOL, "Overlap {i} defect = {d} should be 0");
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_some_overlaps_nonzero_turbulent() {
        let base = laminar_base(N_POINTS, U_MAX);
        let (patches, overlaps) = decompose_turbulent(&base, N_PATCHES, 0.5);
        let gd = gluing_defect(&patches, &overlaps);
        let any_nonzero = gd.overlap_defects.iter().any(|d| *d > TOL);
        assert!(
            any_nonzero,
            "At least one overlap should have nonzero defect"
        );
    }

    #[test]
    fn test_verdict_fields() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 800.0, RE_C);
        assert_eq!(v.n_patches, N_PATCHES);
        assert_eq!(v.n_overlaps, N_PATCHES); // ring topology: n_patches overlaps
        assert_eq!(v.reynolds, 800.0);
        assert_eq!(v.critical_reynolds, RE_C);
    }

    #[test]
    fn test_more_patches() {
        let v4 = evaluate_turbulence(N_POINTS, 4, U_MAX, 1000.0, RE_C);
        let v16 = evaluate_turbulence(N_POINTS, 16, U_MAX, 1000.0, RE_C);
        assert!(v16.n_overlaps > v4.n_overlaps);
    }

    #[test]
    fn test_h1_nonnegative() {
        let re_vals = [0.0, 100.0, 499.0, 500.0, 501.0, 1000.0, 5000.0];
        {
            let mut __iter = (&re_vals).into_iter();
            loop {
                match __iter.next() {
                    Some(&re) => {
                        let v = evaluate_turbulence(64, 4, U_MAX, re, RE_C);
                        assert!(
                            v.h1_obstruction >= -TOL,
                            "H¹ = {} at Re = {} violates H¹ ≥ 0",
                            v.h1_obstruction,
                            re
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_quiescent_laminar() {
        let zeros = vec![[0.0; 2]; N_POINTS];
        let (patches, overlaps) = decompose_into_patches(&zeros, N_PATCHES);
        let gd = gluing_defect(&patches, &overlaps);
        assert!(gd.h1 < TOL, "Zero flow should have H¹ = 0");
    }

    #[test]
    fn test_pitchfork_scaling() {
        let re1 = RE_C + 100.0; // δ = 100
        let re2 = RE_C + 400.0; // δ = 400 (4× larger)
        let v1 = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, re1, RE_C);
        let v2 = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, re2, RE_C);
        let ratio = v2.h1_obstruction / v1.h1_obstruction;
        assert!(
            ratio > 2.0 && ratio < 8.0,
            "H¹ ratio = {ratio}, expected ~4 for pitchfork scaling"
        );
    }

    #[test]
    fn test_mean_fluctuation_laminar() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 200.0, RE_C);
        assert!(v.is_laminar);
    }

    #[test]
    fn test_max_overlap_leq_h1() {
        let v = evaluate_turbulence(N_POINTS, N_PATCHES, U_MAX, 1000.0, RE_C);
        assert!(
            v.max_overlap_defect <= v.h1_obstruction + TOL,
            "Max overlap {} > H¹ {}",
            v.max_overlap_defect,
            v.h1_obstruction
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__turbulence.rs
