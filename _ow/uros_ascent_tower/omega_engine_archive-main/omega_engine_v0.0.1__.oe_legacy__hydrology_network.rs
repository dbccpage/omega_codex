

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
