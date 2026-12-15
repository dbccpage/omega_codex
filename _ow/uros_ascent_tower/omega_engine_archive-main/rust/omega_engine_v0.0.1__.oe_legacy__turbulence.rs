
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
