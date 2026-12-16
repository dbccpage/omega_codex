// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l446_topographic_hydrology_network__hydrology_network.rs bytes=16398 sha256=bcc7cb843e7df4ef54d464540e37979f3dd4f1d25abe9b974d4c03fe9cdc90bc
//! --- yaml
//! title: topographic_hydrology_network
//! file_name: hydrology_network.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: D8 Flow Routing & Strahler Stream Ordering
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L446 — Topographic Hydrology Network
//!
//! **Operator:** `DEM → FlowDirection → StreamNetwork → Watershed`
//!
//! Implements D8 single-flow-direction routing, Strahler stream ordering,
//! and watershed delineation on gridded elevation data. The Horton ratio
//! deviation serves as the H¹ obstruction.
//!
//! ```text
//! &[Vec<f64>] →[d8_flow_direction]→ Vec<Vec<Option<(i32,i32)>>>
//! &FlowGrid →[flow_accumulation]→ Vec<Vec<usize>>
//! &[StreamSegment] →[strahler_order]→ Vec<StreamOrder>
//! (&FlowGrid, (usize,usize)) →[watershed_delineation]→ Watershed
//! ```
//!
//! ## H¹ Obstruction
//! Horton ratio deviation: |R_b − R_b_expected| where R_b is the bifurcation
//! ratio (N_ω / N_{ω+1}). Deviation from ~3-5 indicates artificial drainage
//! patterns or DEM artefacts (topological inconsistency in the stream sheaf).
//!
//! ## Tower bridges
//! ```text
//! down → L437 (Geographic Surface — elevation field, drainage basins)
//!        L444 (Coordinate Manifold — grid georeferencing)
//! peer → L438 (Geomorphology — erosion driven by discharge)
//! up   → L040 (Topological Geology — subsurface Darcy flow)
//! ```

// ============================================================================
// Types
// ============================================================================

/// D8 flow direction encoded as (row_offset, col_offset).
/// None indicates a pit (no downslope neighbor).
pub type FlowDir = Option<(i32, i32)>;

/// A flow-direction grid.
#[derive(Debug, Clone)]
pub struct FlowGrid {
    pub rows: usize,
    pub cols: usize,
    pub directions: Vec<Vec<FlowDir>>,
}

/// Flow accumulation grid (number of upstream cells draining through each cell).
#[derive(Debug, Clone)]
pub struct AccumulationGrid {
    pub rows: usize,
    pub cols: usize,
    pub accumulation: Vec<Vec<usize>>,
}

/// A stream segment in the network.
#[derive(Debug, Clone)]
pub struct StreamSegment {
    pub id: usize,
    /// Strahler order of this segment.
    pub order: usize,
    /// IDs of tributary segments flowing into this one.
    pub tributaries: Vec<usize>,
}

/// Strahler order result for a segment.
#[derive(Debug, Clone)]
pub struct StreamOrder {
    pub segment_id: usize,
    pub order: usize,
}

/// A delineated watershed.
#[derive(Debug, Clone)]
pub struct Watershed {
    /// Outlet cell (row, col).
    pub outlet: (usize, usize),
    /// All cells belonging to this watershed.
    pub cells: Vec<(usize, usize)>,
    /// Total area (number of cells).
    pub area_cells: usize,
}

/// Horton ratio diagnostic (H¹ obstruction).
#[derive(Debug, Clone)]
pub struct HortonRatioDiagnostic {
    /// Bifurcation ratios by order.
    pub bifurcation_ratios: Vec<f64>,
    /// Mean bifurcation ratio.
    pub mean_rb: f64,
    /// Deviation from expected (typically 3-5).
    pub deviation: f64,
    pub is_consistent: bool,
}

// ============================================================================
// Morphisms
// ============================================================================

/// D8 flow direction: each cell flows to the steepest downslope neighbor.
///
/// ```text
/// d8_flow_direction: &[Vec<f64>] → FlowGrid
/// ```
///
/// The 8 neighbors are checked; the one with maximum drop wins.
/// Cells with no lower neighbor are pits (FlowDir = None).
pub fn d8_flow_direction(dem: &[Vec<f64>]) -> FlowGrid {
    let rows = dem.len();
    let cols = match dem.first() {
        Some(row) => row.len(),
        None => 0,
    };

    let offsets: [(i32, i32); 8] = [
        (-1, -1),
        (-1, 0),
        (-1, 1),
        (0, -1),
        (0, 1),
        (1, -1),
        (1, 0),
        (1, 1),
    ];

    let directions: Vec<Vec<FlowDir>> = (0..rows)
        .map(|r| {
            (0..cols)
                .map(|c| {
                    let elev = dem[r][c];
                    offsets
                        .iter()
                        .filter_map(|&(dr, dc)| {
                            let nr = r as i32 + dr;
                            let nc = c as i32 + dc;
                            match nr >= 0 && nr < rows as i32 && nc >= 0 && nc < cols as i32 {
                                true => {
                                    let ne = dem[nr as usize][nc as usize];
                                    let dist = match dr.abs() + dc.abs() == 2 {
                                        true => std::f64::consts::SQRT_2,
                                        false => 1.0,
                                    };
                                    let drop = (elev - ne) / dist;
                                    match drop > 0.0 {
                                        true => Some(((dr, dc), drop)),
                                        false => None,
                                    }
                                }
                                false => None,
                            }
                        })
                        .fold(
                            None,
                            |best: Option<((i32, i32), f64)>, (dir, drop)| match best {
                                None => Some((dir, drop)),
                                Some((_, bd)) => match drop > bd {
                                    true => Some((dir, drop)),
                                    false => best,
                                },
                            },
                        )
                        .map(|(dir, _)| dir)
                })
                .collect()
        })
        .collect();

    FlowGrid {
        rows,
        cols,
        directions,
    }
}

/// Flow accumulation: count upstream contributing cells for each cell.
///
/// ```text
/// flow_accumulation: &FlowGrid → AccumulationGrid
/// ```
///
/// Uses iterative routing: each cell starts with 1, passes its total
/// downstream along the flow direction.
pub fn flow_accumulation(grid: &FlowGrid) -> AccumulationGrid {
    // Build in-degree and out-edges
    let total = grid.rows * grid.cols;
    let mut acc = vec![1_usize; total];
    let mut in_degree = vec![0_usize; total];

    let idx = |r: usize, c: usize| -> usize { r * grid.cols + c };

    // Count in-degrees
    (0..grid.rows).for_each(|r| {
        (0..grid.cols).for_each(|c| match grid.directions[r][c] {
            Some((dr, dc)) => {
                let nr = (r as i32 + dr) as usize;
                let nc = (c as i32 + dc) as usize;
                in_degree[idx(nr, nc)] += 1;
            }
            None => {}
        });
    });

    // Topological sort via queue (cells with in_degree=0 first)
    let mut queue: Vec<usize> = (0..total).filter(|&i| in_degree[i] == 0).collect();
    let mut head = 0;

    while head < queue.len() {
        let ci = queue[head];
        head += 1;
        let r = ci / grid.cols;
        let c = ci % grid.cols;
        match grid.directions[r][c] {
            Some((dr, dc)) => {
                let nr = (r as i32 + dr) as usize;
                let nc = (c as i32 + dc) as usize;
                let ni = idx(nr, nc);
                acc[ni] += acc[ci];
                in_degree[ni] -= 1;
                match in_degree[ni] == 0 {
                    true => queue.push(ni),
                    false => {}
                }
            }
            None => {}
        }
    }

    let accumulation: Vec<Vec<usize>> = (0..grid.rows)
        .map(|r| (0..grid.cols).map(|c| acc[idx(r, c)]).collect())
        .collect();

    AccumulationGrid {
        rows: grid.rows,
        cols: grid.cols,
        accumulation,
    }
}

/// Strahler stream ordering for a set of stream segments.
///
/// ```text
/// strahler_order: &[StreamSegment] → Vec<StreamOrder>
/// ```
///
/// Rules:
/// - Headwater (no tributaries): order 1
/// - If max tributary order appears once: inherit it
/// - If max tributary order appears 2+: increment by 1
pub fn strahler_order(segments: &[StreamSegment]) -> Vec<StreamOrder> {
    segments
        .iter()
        .map(|seg| {
            let order = match seg.tributaries.is_empty() {
                true => 1,
                false => {
                    let trib_orders: Vec<usize> = seg
                        .tributaries
                        .iter()
                        .filter_map(|tid| segments.iter().find(|s| s.id == *tid))
                        .map(|s| s.order)
                        .collect();
                    let max_order = trib_orders.iter().copied().fold(0, usize::max);
                    let max_count = trib_orders.iter().filter(|&&o| o == max_order).count();
                    match max_count >= 2 {
                        true => max_order + 1,
                        false => max_order,
                    }
                }
            };
            StreamOrder {
                segment_id: seg.id,
                order,
            }
        })
        .collect()
}

/// Watershed delineation: find all cells draining to a given outlet.
///
/// ```text
/// watershed_delineation: (&FlowGrid, (usize, usize)) → Watershed
/// ```
pub fn watershed_delineation(grid: &FlowGrid, outlet: (usize, usize)) -> Watershed {
    // Build reverse flow graph: for each cell, who flows into it?
    let mut reverse: Vec<Vec<(usize, usize)>> = (0..grid.rows)
        .map(|_| (0..grid.cols).map(|_| Vec::new()).collect::<Vec<_>>())
        .flatten()
        .map(|_: Vec<(usize, usize)>| Vec::new())
        .collect();

    let idx = |r: usize, c: usize| -> usize { r * grid.cols + c };

    (0..grid.rows).for_each(|r| {
        (0..grid.cols).for_each(|c| match grid.directions[r][c] {
            Some((dr, dc)) => {
                let nr = (r as i32 + dr) as usize;
                let nc = (c as i32 + dc) as usize;
                reverse[idx(nr, nc)].push((r, c));
            }
            None => {}
        });
    });

    // BFS from outlet upstream
    let mut visited = vec![false; grid.rows * grid.cols];
    let mut queue = vec![outlet];
    let mut cells = Vec::new();
    visited[idx(outlet.0, outlet.1)] = true;

    let mut head = 0;
    while head < queue.len() {
        let (r, c) = queue[head];
        head += 1;
        cells.push((r, c));
        reverse[idx(r, c)]
            .iter()
            .for_each(|&(ur, uc)| match visited[idx(ur, uc)] {
                true => {}
                false => {
                    visited[idx(ur, uc)] = true;
                    queue.push((ur, uc));
                }
            });
    }

    let area = cells.len();
    Watershed {
        outlet,
        cells,
        area_cells: area,
    }
}

/// Compute Horton bifurcation ratio diagnostic (H¹ obstruction).
///
/// ```text
/// horton_ratio: &[usize] → HortonRatioDiagnostic
/// ```
///
/// Input: count of streams at each Strahler order (index 0 = order 1).
/// R_b = N_ω / N_{ω+1} for each consecutive pair.
pub fn horton_ratio(stream_counts: &[usize], expected_rb: f64) -> HortonRatioDiagnostic {
    let ratios: Vec<f64> = stream_counts
        .windows(2)
        .filter_map(|w| match w[1] > 0 {
            true => Some(w[0] as f64 / w[1] as f64),
            false => None,
        })
        .collect();

    let mean_rb = match ratios.is_empty() {
        true => 0.0,
        false => ratios.iter().sum::<f64>() / ratios.len() as f64,
    };

    let deviation = (mean_rb - expected_rb).abs();

    HortonRatioDiagnostic {
        bifurcation_ratios: ratios,
        mean_rb,
        deviation,
        is_consistent: deviation < 1.5,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_dem() -> Vec<Vec<f64>> {
        // 4×4 DEM sloping to bottom-right
        vec![
            vec![9.0, 8.0, 7.0, 6.0],
            vec![8.0, 7.0, 6.0, 5.0],
            vec![7.0, 6.0, 5.0, 4.0],
            vec![6.0, 5.0, 4.0, 3.0],
        ]
    }

    #[test]
    fn test_d8_flow_direction_size() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        assert_eq!(grid.rows, 4);
        assert_eq!(grid.cols, 4);
    }

    #[test]
    fn test_d8_corner_cell_has_direction() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        // Top-left (9.0) should flow somewhere downslope
        assert!(grid.directions[0][0].is_some());
    }

    #[test]
    fn test_d8_bottom_right_is_pit() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        // Bottom-right (3.0) is the lowest — should be a pit
        assert!(grid.directions[3][3].is_none());
    }

    #[test]
    fn test_flow_accumulation_outlet() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        let acc = flow_accumulation(&grid);
        // The outlet (bottom-right) should accumulate all 16 cells
        assert_eq!(acc.accumulation[3][3], 16);
    }

    #[test]
    fn test_flow_accumulation_corner() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        let acc = flow_accumulation(&grid);
        // Top-left corner has only itself
        assert_eq!(acc.accumulation[0][0], 1);
    }

    #[test]
    fn test_strahler_headwater() {
        let segments = vec![StreamSegment {
            id: 0,
            order: 0,
            tributaries: vec![],
        }];
        let orders = strahler_order(&segments);
        assert_eq!(orders[0].order, 1);
    }

    #[test]
    fn test_strahler_confluence_same_order() {
        let segments = vec![
            StreamSegment {
                id: 0,
                order: 1,
                tributaries: vec![],
            },
            StreamSegment {
                id: 1,
                order: 1,
                tributaries: vec![],
            },
            StreamSegment {
                id: 2,
                order: 0,
                tributaries: vec![0, 1],
            },
        ];
        let orders = strahler_order(&segments);
        // Two order-1 tributaries merge → order 2
        assert_eq!(orders[2].order, 2);
    }

    #[test]
    fn test_strahler_confluence_different_order() {
        let segments = vec![
            StreamSegment {
                id: 0,
                order: 2,
                tributaries: vec![],
            },
            StreamSegment {
                id: 1,
                order: 1,
                tributaries: vec![],
            },
            StreamSegment {
                id: 2,
                order: 0,
                tributaries: vec![0, 1],
            },
        ];
        let orders = strahler_order(&segments);
        // Max order = 2, appears once → inherit 2
        assert_eq!(orders[2].order, 2);
    }

    #[test]
    fn test_watershed_delineation_full() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        let ws = watershed_delineation(&grid, (3, 3));
        // All cells should drain to (3,3)
        assert_eq!(ws.area_cells, 16);
    }

    #[test]
    fn test_horton_ratio_typical() {
        // Typical: 16 order-1, 4 order-2, 1 order-3
        let counts = vec![16, 4, 1];
        let diag = horton_ratio(&counts, 4.0);
        // R_b = 16/4 = 4, 4/1 = 4 → mean = 4
        assert!((diag.mean_rb - 4.0).abs() < 0.1);
        assert!(diag.is_consistent);
    }

    #[test]
    fn test_horton_ratio_anomalous() {
        let counts = vec![100, 1, 1];
        let diag = horton_ratio(&counts, 4.0);
        assert!(!diag.is_consistent);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l446_topographic_hydrology_network__hydrology_network.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hydrology_network.rs bytes=11600 sha256=310bc50e23e764e2df218d78282cf9ae34501ac46bfb4c5b066fddb3647dfe5e


pub type FlowDir = Option<(i32, i32)>;

#[derive(Debug, Clone)]
pub struct FlowGrid {
    pub rows: usize,
    pub cols: usize,
    pub directions: Vec<Vec<FlowDir>>,
}

#[derive(Debug, Clone)]
pub struct AccumulationGrid {
    pub rows: usize,
    pub cols: usize,
    pub accumulation: Vec<Vec<usize>>,
}

#[derive(Debug, Clone)]
pub struct StreamSegment {
    pub id: usize,
    pub order: usize,
    pub tributaries: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct StreamOrder {
    pub segment_id: usize,
    pub order: usize,
}

#[derive(Debug, Clone)]
pub struct Watershed {
    pub outlet: (usize, usize),
    pub cells: Vec<(usize, usize)>,
    pub area_cells: usize,
}

#[derive(Debug, Clone)]
pub struct HortonRatioDiagnostic {
    pub bifurcation_ratios: Vec<f64>,
    pub mean_rb: f64,
    pub deviation: f64,
    pub is_consistent: bool,
}

pub fn d8_flow_direction(dem: &[Vec<f64>]) -> FlowGrid {
    let rows = dem.len();
    let cols = match dem.first() {
        Some(row) => row.len(),
        None => 0,
    };

    let offsets: [(i32, i32); 8] = [
        (-1, -1),
        (-1, 0),
        (-1, 1),
        (0, -1),
        (0, 1),
        (1, -1),
        (1, 0),
        (1, 1),
    ];

    let directions: Vec<Vec<FlowDir>> = (0..rows)
        .map(|r| {
            (0..cols)
                .map(|c| {
                    let elev = dem[r][c];
                    offsets
                        .iter()
                        .filter_map(|&(dr, dc)| {
                            let nr = r as i32 + dr;
                            let nc = c as i32 + dc;
                            match nr >= 0 && nr < rows as i32 && nc >= 0 && nc < cols as i32 {
                                true => {
                                    let ne = dem[nr as usize][nc as usize];
                                    let dist = match dr.abs() + dc.abs() == 2 {
                                        true => std::f64::consts::SQRT_2,
                                        false => 1.0,
                                    };
                                    let drop = (elev - ne) / dist;
                                    match drop > 0.0 {
                                        true => Some(((dr, dc), drop)),
                                        false => None,
                                    }
                                }
                                false => None,
                            }
                        })
                        .fold(
                            None,
                            |best: Option<((i32, i32), f64)>, (dir, drop)| match best {
                                None => Some((dir, drop)),
                                Some((_, bd)) => match drop > bd {
                                    true => Some((dir, drop)),
                                    false => best,
                                },
                            },
                        )
                        .map(|(dir, _)| dir)
                })
                .collect()
        })
        .collect();

    FlowGrid {
        rows,
        cols,
        directions,
    }
}

pub fn flow_accumulation(grid: &FlowGrid) -> AccumulationGrid {
    let total = grid.rows * grid.cols;
    let mut acc = vec![1_usize; total];
    let mut in_degree = vec![0_usize; total];

    let idx = |r: usize, c: usize| -> usize { r * grid.cols + c };

    (0..grid.rows).for_each(|r| {
        (0..grid.cols).for_each(|c| match grid.directions[r][c] {
            Some((dr, dc)) => {
                let nr = (r as i32 + dr) as usize;
                let nc = (c as i32 + dc) as usize;
                in_degree[idx(nr, nc)] += 1;
            }
            None => {}
        });
    });

    let mut queue: Vec<usize> = (0..total).filter(|&i| in_degree[i] == 0).collect();
    let mut head = 0;

    while head < queue.len() {
        let ci = queue[head];
        head += 1;
        let r = ci / grid.cols;
        let c = ci % grid.cols;
        match grid.directions[r][c] {
            Some((dr, dc)) => {
                let nr = (r as i32 + dr) as usize;
                let nc = (c as i32 + dc) as usize;
                let ni = idx(nr, nc);
                acc[ni] += acc[ci];
                in_degree[ni] -= 1;
                match in_degree[ni] == 0 {
                    true => queue.push(ni),
                    false => {}
                }
            }
            None => {}
        }
    }

    let accumulation: Vec<Vec<usize>> = (0..grid.rows)
        .map(|r| (0..grid.cols).map(|c| acc[idx(r, c)]).collect())
        .collect();

    AccumulationGrid {
        rows: grid.rows,
        cols: grid.cols,
        accumulation,
    }
}

pub fn strahler_order(segments: &[StreamSegment]) -> Vec<StreamOrder> {
    segments
        .iter()
        .map(|seg| {
            let order = match seg.tributaries.is_empty() {
                true => 1,
                false => {
                    let trib_orders: Vec<usize> = seg
                        .tributaries
                        .iter()
                        .filter_map(|tid| segments.iter().find(|s| s.id == *tid))
                        .map(|s| s.order)
                        .collect();
                    let max_order = trib_orders.iter().copied().fold(0, usize::max);
                    let max_count = trib_orders.iter().filter(|&&o| o == max_order).count();
                    match max_count >= 2 {
                        true => max_order + 1,
                        false => max_order,
                    }
                }
            };
            StreamOrder {
                segment_id: seg.id,
                order,
            }
        })
        .collect()
}

pub fn watershed_delineation(grid: &FlowGrid, outlet: (usize, usize)) -> Watershed {
    let mut reverse: Vec<Vec<(usize, usize)>> = (0..grid.rows)
        .map(|_| (0..grid.cols).map(|_| Vec::new()).collect::<Vec<_>>())
        .flatten()
        .map(|_: Vec<(usize, usize)>| Vec::new())
        .collect();

    let idx = |r: usize, c: usize| -> usize { r * grid.cols + c };

    (0..grid.rows).for_each(|r| {
        (0..grid.cols).for_each(|c| match grid.directions[r][c] {
            Some((dr, dc)) => {
                let nr = (r as i32 + dr) as usize;
                let nc = (c as i32 + dc) as usize;
                reverse[idx(nr, nc)].push((r, c));
            }
            None => {}
        });
    });

    let mut visited = vec![false; grid.rows * grid.cols];
    let mut queue = vec![outlet];
    let mut cells = Vec::new();
    visited[idx(outlet.0, outlet.1)] = true;

    let mut head = 0;
    while head < queue.len() {
        let (r, c) = queue[head];
        head += 1;
        cells.push((r, c));
        reverse[idx(r, c)]
            .iter()
            .for_each(|&(ur, uc)| match visited[idx(ur, uc)] {
                true => {}
                false => {
                    visited[idx(ur, uc)] = true;
                    queue.push((ur, uc));
                }
            });
    }

    let area = cells.len();
    Watershed {
        outlet,
        cells,
        area_cells: area,
    }
}

pub fn horton_ratio(stream_counts: &[usize], expected_rb: f64) -> HortonRatioDiagnostic {
    let ratios: Vec<f64> = stream_counts
        .windows(2)
        .filter_map(|w| match w[1] > 0 {
            true => Some(w[0] as f64 / w[1] as f64),
            false => None,
        })
        .collect();

    let mean_rb = match ratios.is_empty() {
        true => 0.0,
        false => ratios.iter().sum::<f64>() / ratios.len() as f64,
    };

    let deviation = (mean_rb - expected_rb).abs();

    HortonRatioDiagnostic {
        bifurcation_ratios: ratios,
        mean_rb,
        deviation,
        is_consistent: deviation < 1.5,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_dem() -> Vec<Vec<f64>> {
        vec![
            vec![9.0, 8.0, 7.0, 6.0],
            vec![8.0, 7.0, 6.0, 5.0],
            vec![7.0, 6.0, 5.0, 4.0],
            vec![6.0, 5.0, 4.0, 3.0],
        ]
    }

    #[test]
    fn test_d8_flow_direction_size() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        assert_eq!(grid.rows, 4);
        assert_eq!(grid.cols, 4);
    }

    #[test]
    fn test_d8_corner_cell_has_direction() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        assert!(grid.directions[0][0].is_some());
    }

    #[test]
    fn test_d8_bottom_right_is_pit() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        assert!(grid.directions[3][3].is_none());
    }

    #[test]
    fn test_flow_accumulation_outlet() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        let acc = flow_accumulation(&grid);
        assert_eq!(acc.accumulation[3][3], 16);
    }

    #[test]
    fn test_flow_accumulation_corner() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        let acc = flow_accumulation(&grid);
        assert_eq!(acc.accumulation[0][0], 1);
    }

    #[test]
    fn test_strahler_headwater() {
        let segments = vec![StreamSegment {
            id: 0,
            order: 0,
            tributaries: vec![],
        }];
        let orders = strahler_order(&segments);
        assert_eq!(orders[0].order, 1);
    }

    #[test]
    fn test_strahler_confluence_same_order() {
        let segments = vec![
            StreamSegment {
                id: 0,
                order: 1,
                tributaries: vec![],
            },
            StreamSegment {
                id: 1,
                order: 1,
                tributaries: vec![],
            },
            StreamSegment {
                id: 2,
                order: 0,
                tributaries: vec![0, 1],
            },
        ];
        let orders = strahler_order(&segments);
        assert_eq!(orders[2].order, 2);
    }

    #[test]
    fn test_strahler_confluence_different_order() {
        let segments = vec![
            StreamSegment {
                id: 0,
                order: 2,
                tributaries: vec![],
            },
            StreamSegment {
                id: 1,
                order: 1,
                tributaries: vec![],
            },
            StreamSegment {
                id: 2,
                order: 0,
                tributaries: vec![0, 1],
            },
        ];
        let orders = strahler_order(&segments);
        assert_eq!(orders[2].order, 2);
    }

    #[test]
    fn test_watershed_delineation_full() {
        let dem = simple_dem();
        let grid = d8_flow_direction(&dem);
        let ws = watershed_delineation(&grid, (3, 3));
        assert_eq!(ws.area_cells, 16);
    }

    #[test]
    fn test_horton_ratio_typical() {
        let counts = vec![16, 4, 1];
        let diag = horton_ratio(&counts, 4.0);
        assert!((diag.mean_rb - 4.0).abs() < 0.1);
        assert!(diag.is_consistent);
    }

    #[test]
    fn test_horton_ratio_anomalous() {
        let counts = vec![100, 1, 1];
        let diag = horton_ratio(&counts, 4.0);
        assert!(!diag.is_consistent);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__hydrology_network.rs
