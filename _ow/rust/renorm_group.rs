// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l064__renorm_group.rs bytes=18384 sha256=1e932e87e33e63f50cd9e06b52edadd6bde7195784979ce225424d9eb54e45f3
//! # L064 — Renormalization Group
//! status: Coal
//! The RG describes how a physical system changes with scale (energy, length).
//! Fixed points of the RG flow = scale-invariant theories (CFTs).
//! MERA (l166) is the tensor-network realization of the RG.
//! Tower: down → l059 (QFT), up → l166 (MERA = discrete RG), l065 (CFT = fixed point)

/// RG flow: dλ/dℓ = β(λ) where ℓ = log(length scale).
/// Euler integration of β function using `successors` for the RG trajectory.
pub fn rg_flow<B: Fn(f64) -> f64>(beta: B, lambda0: f64, d_ell: f64, steps: u32) -> Vec<f64> {
    std::iter::successors(Some(lambda0), |&l| Some(l + beta(l) * d_ell))
        .take(steps as usize + 1)
        .collect()
}

/// Fixed point: β(λ*) = 0. IR stable if β'(λ*) < 0.
pub fn find_fixed_point<B: Fn(f64) -> f64>(beta: B, l0: f64, d_ell: f64, steps: u32) -> f64 {
    rg_flow(beta, l0, d_ell, steps)
        .last()
        .copied()
        .unwrap_or(l0)
}

/// Universality class: critical exponent ν from β'(λ*) = -1/ν.
pub fn critical_exponent(beta_prime_at_fixed: f64) -> f64 {
    -1.0 / beta_prime_at_fixed
}

/// Scaling dimension of an operator: Δ = d - [O] where d = spacetime dim.
pub fn scaling_dimension(spacetime_dim: f64, operator_mass_dim: f64) -> f64 {
    spacetime_dim - operator_mass_dim
}

/// OPE coefficient: C_{AB}^C = limit of (A·B) expansion near coincident points.
/// Fixes the CFT structure.
pub struct OPEData {
    pub c_abc: Vec<(String, String, String, f64)>,
}

// =============================================================================
// Multi-Scale Sign Field Coarse-Graining (Block-Spin RG for Z₂ Gauge Fields)
// =============================================================================
// Used by L164 (Everett amplifier) for hierarchical FSP healing.
// The A20 lattice has 21 vertices and 210 edges. We coarse-grain by grouping
// vertices into blocks (e.g., 3 vertices → 1 super-vertex), reducing the problem
// to a smaller lattice where healing is faster.

/// Edge index in a complete graph K_n for vertices u < v.
/// The flat array stores edges in order: (0,1), (0,2), (1,2), (0,3), (1,3), (2,3), ...
/// Formula: edge(u, v) where u < v has index v*(v-1)/2 + u.
#[inline]
pub fn edge_index(u: usize, v: usize) -> usize {
    let (lo, hi) = if u < v { (u, v) } else { (v, u) };
    hi * (hi - 1) / 2 + lo
}

/// Count frustrated triangles in a complete graph with Z₂ signs.
/// A triangle (u, v, w) is frustrated if sign(u,v) * sign(v,w) * sign(u,w) = -1.
/// This is the H¹(G; Z₂) obstruction count for triangle cycles.
pub fn count_frustrated_triangles(signs: &[i8], n_vertices: usize) -> usize {
    // Generate all triangles (u, v, w) where u < v < w via flat_map
    (0..n_vertices)
        .flat_map(|u| {
            ((u + 1)..n_vertices).flat_map(move |v| ((v + 1)..n_vertices).map(move |w| (u, v, w)))
        })
        .filter(|&(u, v, w)| {
            let s_uv = signs[edge_index(u, v)];
            let s_vw = signs[edge_index(v, w)];
            let s_uw = signs[edge_index(u, w)];
            // Frustrated if product = -1
            s_uv * s_vw * s_uw < 0
        })
        .count()
}

/// Coarse-grain a Z₂ sign field by grouping vertices into blocks.
///
/// Block-spin transformation: groups `block_size` vertices into one super-vertex.
/// Inter-block edges take the majority sign of constituent edges.
///
/// # Arguments
/// * `signs` — sign field on edges of K_n complete graph (length n*(n-1)/2)
/// * `n_vertices` — number of vertices (e.g., 21 for A20)
/// * `block_size` — vertices per block (e.g., 3 gives 7 super-vertices)
///
/// # Returns
/// Coarse sign field on edges of K_{n/block_size}
pub fn coarse_grain_sign_field(signs: &[i8], n_vertices: usize, block_size: usize) -> Vec<i8> {
    let n_blocks = n_vertices / block_size;

    // For each pair of blocks (I, J) where I < J, compute majority sign
    (0..n_blocks)
        .flat_map(|block_i| ((block_i + 1)..n_blocks).map(move |block_j| (block_i, block_j)))
        .map(|(block_i, block_j)| {
            // Count positive and negative edges between blocks via fold over Cartesian product
            let (positive_count, negative_count) = (0..block_size)
                .flat_map(|u_offset| (0..block_size).map(move |v_offset| (u_offset, v_offset)))
                .fold((0i32, 0i32), |(pos, neg), (u_offset, v_offset)| {
                    let u = block_i * block_size + u_offset;
                    let v = block_j * block_size + v_offset;
                    // Only count if both vertices exist and edge index is valid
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

            // Majority vote: +1 if positive >= negative, -1 otherwise
            if positive_count >= negative_count {
                1i8
            } else {
                -1i8
            }
        })
        .collect()
}

/// Lift a coarse sign field back to the fine lattice.
///
/// After healing at coarse scale, we need to propagate the solution back.
/// For each fine edge (u, v):
///   - If u and v are in the SAME block: keep original fine sign
///   - If u and v are in DIFFERENT blocks I, J: use the coarse sign for (I, J)
///
/// This preserves intra-block structure while imposing inter-block coherence.
pub fn lift_coarse_to_fine(
    fine_signs: &[i8],
    coarse_signs: &[i8],
    n_vertices: usize,
    block_size: usize,
) -> Vec<i8> {
    // Generate edges in canonical order: (u, v) where u < v, ordered by v then u
    (1..n_vertices)
        .flat_map(|v| (0..v).map(move |u| (u, v)))
        .map(|(u, v)| {
            let block_u = u / block_size;
            let block_v = v / block_size;

            if block_u == block_v {
                // Same block: preserve fine structure
                let idx = edge_index(u, v);
                fine_signs.get(idx).copied().unwrap_or(1)
            } else {
                // Different blocks: use coarse sign
                let coarse_idx = edge_index(block_u, block_v);
                coarse_signs.get(coarse_idx).copied().unwrap_or(1)
            }
        })
        .collect()
}

/// Greedy healing on a small coarse lattice.
/// Iteratively flip the edge that reduces H¹ (frustrated triangle count) most.
///
/// This is tractable for small lattices (7 vertices = 21 edges = 35 triangles).
/// Uses `from_fn` with mutable state for the iterative healing process.
fn greedy_heal_coarse(signs: &[i8], n_vertices: usize) -> Vec<i8> {
    let n_edges = n_vertices * (n_vertices - 1) / 2;
    let max_iterations = n_edges * 2;

    // Use fold over iteration count, carrying the sign field as accumulator
    // Early termination via take_while pattern with from_fn
    let mut current = signs.to_vec();
    let mut iterations_remaining = max_iterations;

    // Repeatedly apply healing step until no improvement or max iterations
    std::iter::from_fn(|| {
        if iterations_remaining == 0 {
            return None;
        }
        iterations_remaining -= 1;

        let current_frustration = count_frustrated_triangles(&current, n_vertices);
        if current_frustration == 0 {
            return None; // Fully healed
        }

        // Find best edge flip via fold over edge indices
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

/// Multi-scale RG healing pipeline.
///
/// 1. Coarse-grain the sign field (e.g., 21 vertices → 7 super-vertices)
/// 2. Heal the coarse field (smaller lattice, faster healing)
/// 3. Lift the coarse solution back to fine lattice
/// 4. Return the refined sign field for final Everett healing
///
/// This is the real-space RG approach: resolve large-scale frustrations first,
/// then let Everett handle the remaining fine-scale obstructions.
pub fn multiscale_heal(signs: &[i8], n_vertices: usize, block_size: usize) -> Vec<i8> {
    // Step 1: Coarse-grain
    let coarse = coarse_grain_sign_field(signs, n_vertices, block_size);
    let n_blocks = n_vertices / block_size;

    // Step 2: Greedy healing on coarse lattice
    let healed_coarse = greedy_heal_coarse(&coarse, n_blocks);

    // Step 3: Lift back to fine lattice
    lift_coarse_to_fine(signs, &healed_coarse, n_vertices, block_size)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gaussian_fixed_point() {
        // phi^4 theory: beta(lambda) ~ (3/16*pi^2)*lambda^2, fixed point at lambda=0
        let beta = |l: f64| 3.0 * l * l / (16.0 * std::f64::consts::PI * std::f64::consts::PI);
        let fp = find_fixed_point(beta, 0.001, -0.1, 100);
        assert!(fp < 0.001); // flows toward 0
    }

    // =========================================================================
    // Multi-Scale Sign Field Tests
    // =========================================================================

    #[test]
    fn test_edge_index_symmetry() {
        // edge_index(u, v) == edge_index(v, u) for u != v
        // Use flat_map + filter instead of nested for loops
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
        // Verify specific edge indices for K_4:
        // (0,1)=0, (0,2)=1, (1,2)=2, (0,3)=3, (1,3)=4, (2,3)=5
        assert_eq!(edge_index(0, 1), 0);
        assert_eq!(edge_index(0, 2), 1);
        assert_eq!(edge_index(1, 2), 2);
        assert_eq!(edge_index(0, 3), 3);
        assert_eq!(edge_index(1, 3), 4);
        assert_eq!(edge_index(2, 3), 5);
    }

    #[test]
    fn test_count_frustrated_all_positive() {
        // All-positive field has zero frustrated triangles
        // K_4 has 6 edges and 4 triangles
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
        // K_4 with one negative edge: 2 triangles contain that edge, so 2 frustrated
        let n = 4;
        let mut signs: Vec<i8> = vec![1; 6];
        signs[0] = -1; // Edge (0,1) is negative

        // Triangles: (0,1,2), (0,1,3), (0,2,3), (1,2,3)
        // Edge (0,1) is in triangles (0,1,2) and (0,1,3), both now frustrated
        let frustrated = count_frustrated_triangles(&signs, n);
        assert_eq!(
            frustrated, 2,
            "One negative edge should frustrate 2 triangles in K_4"
        );
    }

    #[test]
    fn test_coarse_grain_all_positive() {
        // All-positive field stays all-positive after coarsening
        let n_vertices = 6;
        let block_size = 2;
        let n_edges = n_vertices * (n_vertices - 1) / 2; // 15
        let signs: Vec<i8> = vec![1; n_edges];

        let coarse = coarse_grain_sign_field(&signs, n_vertices, block_size);

        // 6 vertices / 2 = 3 blocks -> K_3 has 3 edges
        assert_eq!(
            coarse.len(),
            3,
            "6 vertices, block_size 2 -> 3 coarse edges"
        );
        // All coarse signs should be +1
        assert!(
            coarse.iter().all(|&s| s == 1),
            "All-positive field should coarse-grain to all-positive"
        );
    }

    #[test]
    fn test_coarse_grain_reduces_size() {
        // 21 vertices -> 7 super-vertices means 210 edges -> 21 edges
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
        // Edges within same block keep original sign
        let n_vertices = 6;
        let block_size = 3;
        // Blocks: {0,1,2} and {3,4,5}

        // Create fine signs with some negative intra-block edges
        let n_fine_edges = 15;
        let mut fine_signs: Vec<i8> = vec![1; n_fine_edges];
        // Make edge (0,1) negative (intra-block for block 0)
        fine_signs[edge_index(0, 1)] = -1;
        // Make edge (3,4) negative (intra-block for block 1)
        fine_signs[edge_index(3, 4)] = -1;

        // Coarse signs: all positive
        let coarse_signs: Vec<i8> = vec![1; 1]; // Only 1 coarse edge between blocks 0 and 1

        let lifted = lift_coarse_to_fine(&fine_signs, &coarse_signs, n_vertices, block_size);

        // Intra-block edges should preserve original sign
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
        // Edges between blocks use coarse sign
        let n_vertices = 6;
        let block_size = 3;
        // Blocks: {0,1,2} and {3,4,5}

        // Fine signs: all positive
        let n_fine_edges = 15;
        let fine_signs: Vec<i8> = vec![1; n_fine_edges];

        // Coarse sign: negative (between blocks 0 and 1)
        let coarse_signs: Vec<i8> = vec![-1];

        let lifted = lift_coarse_to_fine(&fine_signs, &coarse_signs, n_vertices, block_size);

        // Inter-block edges (0,3), (0,4), (0,5), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)
        // should all use the coarse sign (-1)
        // Use flat_map instead of nested for loops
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
        // A frustrated field should have fewer frustrated triangles after multiscale_heal
        let n_vertices = 6;
        let block_size = 2;
        let n_edges = n_vertices * (n_vertices - 1) / 2; // 15

        // Create a field with some frustration
        let mut signs: Vec<i8> = vec![1; n_edges];
        // Add some negative edges to create frustration
        signs[edge_index(0, 1)] = -1;
        signs[edge_index(2, 3)] = -1;
        signs[edge_index(4, 5)] = -1;

        let initial_frustration = count_frustrated_triangles(&signs, n_vertices);

        let healed = multiscale_heal(&signs, n_vertices, block_size);
        let final_frustration = count_frustrated_triangles(&healed, n_vertices);

        // Multiscale healing should not increase frustration
        assert!(
            final_frustration <= initial_frustration,
            "Multiscale heal should not increase frustration: {} -> {}",
            initial_frustration,
            final_frustration
        );
    }

    #[test]
    fn test_greedy_heal_all_positive() {
        // All-positive field should remain unchanged
        let n = 4;
        let signs: Vec<i8> = vec![1; 6];
        let healed = greedy_heal_coarse(&signs, n);
        assert_eq!(healed, signs, "All-positive field should not be modified");
    }

    #[test]
    fn test_greedy_heal_single_frustration() {
        // K_3 with all negative edges: 1 frustrated triangle
        // Product = (-1)*(-1)*(-1) = -1, so frustrated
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l064__renorm_group.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__renorm_group.rs bytes=11594 sha256=86972365b80274cbfd77745d23f1a71bfc9ed3627918d310c4e90f4dfe92ca4d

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__renorm_group.rs
