
pub fn rg_flow<B: Fn(f64) -> f64>(beta: B, lambda0: f64, d_ell: f64, steps: u32) -> Vec<f64> {
    std::iter::successors(Some(lambda0), |&l| Some(l + beta(l) * d_ell))
        .take(steps as usize + 1)
        .collect()
}

pub fn find_fixed_point<B: Fn(f64) -> f64>(beta: B, l0: f64, d_ell: f64, steps: u32) -> f64 {
    rg_flow(beta, l0, d_ell, steps)
        .last()
        .copied()
        .unwrap_or(l0)
}

pub fn critical_exponent(beta_prime_at_fixed: f64) -> f64 {
    -1.0 / beta_prime_at_fixed
}

pub fn scaling_dimension(spacetime_dim: f64, operator_mass_dim: f64) -> f64 {
    spacetime_dim - operator_mass_dim
}

pub struct OPEData {
    pub c_abc: Vec<(String, String, String, f64)>,
}

#[inline]
pub fn edge_index(u: usize, v: usize) -> usize {
    let (lo, hi) = if u < v { (u, v) } else { (v, u) };
    hi * (hi - 1) / 2 + lo
}

pub fn count_frustrated_triangles(signs: &[i8], n_vertices: usize) -> usize {
    (0..n_vertices)
        .flat_map(|u| {
            ((u + 1)..n_vertices).flat_map(move |v| ((v + 1)..n_vertices).map(move |w| (u, v, w)))
        })
        .filter(|&(u, v, w)| {
            let s_uv = signs[edge_index(u, v)];
            let s_vw = signs[edge_index(v, w)];
            let s_uw = signs[edge_index(u, w)];
            s_uv * s_vw * s_uw < 0
        })
        .count()
}

pub fn coarse_grain_sign_field(signs: &[i8], n_vertices: usize, block_size: usize) -> Vec<i8> {
    let n_blocks = n_vertices / block_size;

    (0..n_blocks)
        .flat_map(|block_i| ((block_i + 1)..n_blocks).map(move |block_j| (block_i, block_j)))
        .map(|(block_i, block_j)| {
            let (positive_count, negative_count) = (0..block_size)
                .flat_map(|u_offset| (0..block_size).map(move |v_offset| (u_offset, v_offset)))
                .fold((0i32, 0i32), |(pos, neg), (u_offset, v_offset)| {
                    let u = block_i * block_size + u_offset;
                    let v = block_j * block_size + v_offset;
                    if u < n_vertices && v < n_vertices {
                        let idx = edge_index(u, v);
                        if idx < signs.len() {
                            return if signs[idx] > 0 {
                                (pos + 1, neg)
                            } else {
                                (pos, neg + 1)
                            };
                        }
                    }
                    (pos, neg)
                });

            if positive_count >= negative_count {
                1i8
            } else {
                -1i8
            }
        })
        .collect()
}

pub fn lift_coarse_to_fine(
    fine_signs: &[i8],
    coarse_signs: &[i8],
    n_vertices: usize,
    block_size: usize,
) -> Vec<i8> {
    (1..n_vertices)
        .flat_map(|v| (0..v).map(move |u| (u, v)))
        .map(|(u, v)| {
            let block_u = u / block_size;
            let block_v = v / block_size;

            if block_u == block_v {
                let idx = edge_index(u, v);
                fine_signs.get(idx).copied().unwrap_or(1)
            } else {
                let coarse_idx = edge_index(block_u, block_v);
                coarse_signs.get(coarse_idx).copied().unwrap_or(1)
            }
        })
        .collect()
}

fn greedy_heal_coarse(signs: &[i8], n_vertices: usize) -> Vec<i8> {
    let n_edges = n_vertices * (n_vertices - 1) / 2;
    let max_iterations = n_edges * 2;

    let mut current = signs.to_vec();
    let mut iterations_remaining = max_iterations;

    std::iter::from_fn(|| {
        if iterations_remaining == 0 {
            return None;
        }
        iterations_remaining -= 1;

        let current_frustration = count_frustrated_triangles(&current, n_vertices);
        if current_frustration == 0 {
            return None; // Fully healed
        }

        let best_flip = (0..n_edges).fold(None::<(usize, i32)>, |best, edge_idx| {
            let mut candidate = current.clone();
            candidate[edge_idx] = -candidate[edge_idx];

            let new_frustration = count_frustrated_triangles(&candidate, n_vertices);
            let reduction = current_frustration as i32 - new_frustration as i32;

            match best {
                Some((_, best_reduction)) if reduction > best_reduction => {
                    Some((edge_idx, reduction))
                }
                None if reduction > 0 => Some((edge_idx, reduction)),
                _ => best,
            }
        });

        match best_flip {
            Some((idx, reduction)) if reduction > 0 => {
                current[idx] = -current[idx];
                Some(()) // Continue iteration
            }
            _ => None, // No improvement possible
        }
    })
    .for_each(|_| {}); // Consume the iterator to drive the mutation

    current
}

pub fn multiscale_heal(signs: &[i8], n_vertices: usize, block_size: usize) -> Vec<i8> {
    let coarse = coarse_grain_sign_field(signs, n_vertices, block_size);
    let n_blocks = n_vertices / block_size;

    let healed_coarse = greedy_heal_coarse(&coarse, n_blocks);

    lift_coarse_to_fine(signs, &healed_coarse, n_vertices, block_size)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gaussian_fixed_point() {
        let beta = |l: f64| 3.0 * l * l / (16.0 * std::f64::consts::PI * std::f64::consts::PI);
        let fp = find_fixed_point(beta, 0.001, -0.1, 100);
        assert!(fp < 0.001); // flows toward 0
    }

    #[test]
    fn test_edge_index_symmetry() {
        let violations: Vec<_> = (0..10usize)
            .flat_map(|u| (0..10usize).map(move |v| (u, v)))
            .filter(|&(u, v)| u != v)
            .filter(|&(u, v)| edge_index(u, v) != edge_index(v, u))
            .collect();

        assert!(
            violations.is_empty(),
            "edge_index should be symmetric, violations: {:?}",
            violations
        );
    }

    #[test]
    fn test_edge_index_values() {
        assert_eq!(edge_index(0, 1), 0);
        assert_eq!(edge_index(0, 2), 1);
        assert_eq!(edge_index(1, 2), 2);
        assert_eq!(edge_index(0, 3), 3);
        assert_eq!(edge_index(1, 3), 4);
        assert_eq!(edge_index(2, 3), 5);
    }

    #[test]
    fn test_count_frustrated_all_positive() {
        let n = 4;
        let n_edges = n * (n - 1) / 2; // 6
        let signs: Vec<i8> = vec![1; n_edges];
        let frustrated = count_frustrated_triangles(&signs, n);
        assert_eq!(
            frustrated, 0,
            "All-positive field should have no frustrated triangles"
        );
    }

    #[test]
    fn test_count_frustrated_one_negative() {
        let n = 4;
        let mut signs: Vec<i8> = vec![1; 6];
        signs[0] = -1; // Edge (0,1) is negative

        let frustrated = count_frustrated_triangles(&signs, n);
        assert_eq!(
            frustrated, 2,
            "One negative edge should frustrate 2 triangles in K_4"
        );
    }

    #[test]
    fn test_coarse_grain_all_positive() {
        let n_vertices = 6;
        let block_size = 2;
        let n_edges = n_vertices * (n_vertices - 1) / 2; // 15
        let signs: Vec<i8> = vec![1; n_edges];

        let coarse = coarse_grain_sign_field(&signs, n_vertices, block_size);

        assert_eq!(
            coarse.len(),
            3,
            "6 vertices, block_size 2 -> 3 coarse edges"
        );
        assert!(
            coarse.iter().all(|&s| s == 1),
            "All-positive field should coarse-grain to all-positive"
        );
    }

    #[test]
    fn test_coarse_grain_reduces_size() {
        let n_vertices = 21;
        let block_size = 3;
        let n_fine_edges = n_vertices * (n_vertices - 1) / 2; // 210
        let signs: Vec<i8> = vec![1; n_fine_edges];

        let coarse = coarse_grain_sign_field(&signs, n_vertices, block_size);

        let n_blocks = n_vertices / block_size; // 7
        let expected_coarse_edges = n_blocks * (n_blocks - 1) / 2; // 21
        assert_eq!(
            coarse.len(),
            expected_coarse_edges,
            "21 vertices / 3 = 7 blocks -> 21 coarse edges"
        );
    }

    #[test]
    fn test_lift_preserves_intra_block() {
        let n_vertices = 6;
        let block_size = 3;

        let n_fine_edges = 15;
        let mut fine_signs: Vec<i8> = vec![1; n_fine_edges];
        fine_signs[edge_index(0, 1)] = -1;
        fine_signs[edge_index(3, 4)] = -1;

        let coarse_signs: Vec<i8> = vec![1; 1]; // Only 1 coarse edge between blocks 0 and 1

        let lifted = lift_coarse_to_fine(&fine_signs, &coarse_signs, n_vertices, block_size);

        assert_eq!(
            lifted[edge_index(0, 1)],
            -1,
            "Intra-block edge (0,1) should preserve original sign"
        );
        assert_eq!(
            lifted[edge_index(3, 4)],
            -1,
            "Intra-block edge (3,4) should preserve original sign"
        );
    }

    #[test]
    fn test_lift_uses_coarse_for_inter_block() {
        let n_vertices = 6;
        let block_size = 3;

        let n_fine_edges = 15;
        let fine_signs: Vec<i8> = vec![1; n_fine_edges];

        let coarse_signs: Vec<i8> = vec![-1];

        let lifted = lift_coarse_to_fine(&fine_signs, &coarse_signs, n_vertices, block_size);

        let violations: Vec<_> = (0..3usize)
            .flat_map(|u| (3..6usize).map(move |v| (u, v)))
            .filter(|&(u, v)| lifted[edge_index(u, v)] != -1)
            .collect();

        assert!(
            violations.is_empty(),
            "Inter-block edges should use coarse sign, violations: {:?}",
            violations
        );
    }

    #[test]
    fn test_multiscale_reduces_frustration() {
        let n_vertices = 6;
        let block_size = 2;
        let n_edges = n_vertices * (n_vertices - 1) / 2; // 15

        let mut signs: Vec<i8> = vec![1; n_edges];
        signs[edge_index(0, 1)] = -1;
        signs[edge_index(2, 3)] = -1;
        signs[edge_index(4, 5)] = -1;

        let initial_frustration = count_frustrated_triangles(&signs, n_vertices);

        let healed = multiscale_heal(&signs, n_vertices, block_size);
        let final_frustration = count_frustrated_triangles(&healed, n_vertices);

        assert!(
            final_frustration <= initial_frustration,
            "Multiscale heal should not increase frustration: {} -> {}",
            initial_frustration,
            final_frustration
        );
    }

    #[test]
    fn test_greedy_heal_all_positive() {
        let n = 4;
        let signs: Vec<i8> = vec![1; 6];
        let healed = greedy_heal_coarse(&signs, n);
        assert_eq!(healed, signs, "All-positive field should not be modified");
    }

    #[test]
    fn test_greedy_heal_single_frustration() {
        let n = 3;
        let signs: Vec<i8> = vec![-1, -1, -1]; // All edges negative

        let initial = count_frustrated_triangles(&signs, n);
        assert_eq!(
            initial, 1,
            "All-negative K_3 should have 1 frustrated triangle"
        );

        let healed = greedy_heal_coarse(&signs, n);
        let final_count = count_frustrated_triangles(&healed, n);
        assert_eq!(
            final_count, 0,
            "Greedy heal should remove frustration from K_3"
        );
    }
}
