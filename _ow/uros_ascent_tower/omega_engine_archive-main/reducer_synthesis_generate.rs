use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use std::collections::HashSet;

use crate::obstruction_engine::policies::hypothesis::Observation;
use crate::obstruction_engine::algebra::expr_features::extract_features;

use super::canonical::canonicalize;
use super::expr::Expr;

pub const DEFAULT_CONSTANTS: &[f64] = &[0.0, 1.0, -1.0, 2.0, 10.0];

pub fn seed_expressions(input_arity: usize) -> Vec<Expr> {
    let mut out = (0..input_arity).map(Expr::Input).collect::<Vec<_>>();
    out.extend(DEFAULT_CONSTANTS.iter().copied().map(Expr::Const));
    out
}

pub fn generate_exact_size_in_region(
    size: usize,
    pools_by_size: &[Vec<Expr>],
    input_arity: usize,
    region_mask: u64,
    phi_cutoff: Result<f64, ReducerFailure>,
    data: Option<&[Observation]>,
) -> Vec<Expr> {
    if size == 0 {
        return Vec::new();
    }
    if size == 1 {
        return seed_expressions(input_arity);
    }

    let mut seen = HashSet::new();
    let mut out = Vec::new();

    let mut generated_count = 0;
    let mut pruned_by_phi = 0;
    let mut pruned_by_region = 0;
    let mut total_phi_generated = 0.0;
    let mut valid_phi_count = 0;

    for child in &pools_by_size[size - 1] {
        let mut unaries = Vec::new();
        unaries.push(Expr::Abs(Box::new(child.clone())));
        unaries.push(Expr::DigitSum(Box::new(child.clone())));
        unaries.push(Expr::DigitRev(Box::new(child.clone())));

        for candidate in unaries {
            generated_count += 1;

            let features = extract_features(&candidate);
            if region_mask != 0 && (features & region_mask) == 0 {
                pruned_by_region += 1;
                continue;
            }

            if let (Ok(cutoff), Ok(d)) = (phi_cutoff, data) {
                let mut cache = crate::obstruction_engine::policies::eval_engine::EvalCache::new();
                if let Ok(score) = crate::obstruction_engine::policies::eval_engine::score_expr(
                    &candidate, d, 0.0, &mut cache, cutoff,
                ) {
                    total_phi_generated += score.phi_total;
                    valid_phi_count += 1;
                    if score.phi_total > cutoff {
                        pruned_by_phi += 1;
                        continue;
                    }
                } else {
                    pruned_by_phi += 1;
                    continue;
                }
            }

            let canonical = canonicalize(&candidate);
            if canonical.complexity() != size {
                continue;
            }
            let key = canonical.to_string();
            if seen.insert(key) {
                out.push(canonical);
            }
        }
    }

    for left_size in 1..size {
        let right_size = size.saturating_sub(left_size + 1);
        if right_size == 0 {
            continue;
        }

        for left in &pools_by_size[left_size] {
            for right in &pools_by_size[right_size] {
                let mut candidates = Vec::new();
                candidates.push(Expr::Add(Box::new(left.clone()), Box::new(right.clone())));
                candidates.push(Expr::Sub(Box::new(left.clone()), Box::new(right.clone())));
                candidates.push(Expr::Mul(Box::new(left.clone()), Box::new(right.clone())));
                candidates.push(Expr::DigitZipAdd(
                    Box::new(left.clone()),
                    Box::new(right.clone()),
                ));
                candidates.push(Expr::DigitZipDiff(
                    Box::new(left.clone()),
                    Box::new(right.clone()),
                ));

                for candidate in candidates {
                    generated_count += 1;

                    if matches!(
                        candidate,
                        Expr::Add(_, _) | Expr::Mul(_, _) | Expr::DigitZipAdd(_, _)
                    ) {
                        if left.to_string() > right.to_string() {
                            continue;
                        }
                    }

                    let features = extract_features(&candidate);
                    if region_mask != 0 && (features & region_mask) == 0 {
                        pruned_by_region += 1;
                        continue;
                    }

                    if let (Ok(cutoff), Ok(d)) = (phi_cutoff, data) {
                        let mut cache = crate::obstruction_engine::policies::eval_engine::EvalCache::new();
                        if let Ok(score) = crate::obstruction_engine::policies::eval_engine::score_expr(
                            &candidate, d, 0.0, &mut cache, cutoff,
                        ) {
                            total_phi_generated += score.phi_total;
                            valid_phi_count += 1;
                            if score.phi_total > cutoff {
                                pruned_by_phi += 1;
                                continue;
                            }
                        } else {
                            pruned_by_phi += 1;
                            continue;
                        }
                    }

                    let canonical = canonicalize(&candidate);
                    if canonical.complexity() != size {
                        continue;
                    }
                    let key = canonical.to_string();
                    if seen.insert(key) {
                        out.push(canonical);
                    }
                }
            }
        }
    }

    let dedup_ratio = if generated_count > 0 {
        out.len() as f64 / generated_count as f64
    } else {
        1.0
    };
    let avg_phi_generated = if valid_phi_count > 0 {
        total_phi_generated / valid_phi_count as f64
    } else {
        0.0
    };

    if generated_count > 0 {
        tracing::debug!(
            generated_count = generated_count,
            pruned_by_phi = pruned_by_phi,
            pruned_by_region = pruned_by_region,
            dedup_ratio = dedup_ratio,
            avg_phi_generated = avg_phi_generated,
            "Expression pool layer synthesized geometrically"
        );
    }

    out
}

pub fn generate_all(max_size: usize, input_arity: usize, region_mask: u64) -> Vec<Expr> {
    if max_size == 0 {
        return Vec::new();
    }

    let mut pools_by_size = vec![Vec::new(); max_size + 1];
    let mut out = Vec::new();

    for size in 1..=max_size {
        let exact = generate_exact_size_in_region(
            size,
            &pools_by_size,
            input_arity,
            region_mask,
            None,
            None,
        );
        pools_by_size[size] = exact.clone();
        out.extend(exact);
    }

    out
}
