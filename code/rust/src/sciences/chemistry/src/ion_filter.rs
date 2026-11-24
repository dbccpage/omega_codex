//! Bounded ion-filter geometry and black-box search. AuthorityEffect: None.
//! Conditional finite-grid results do not certify chemistry or global optima.
use std::collections::BTreeMap;

pub type Point = [f64; 3];
pub fn distance(a: Point, b: Point) -> f64 {
    (0..3).map(|i| (a[i] - b[i]).powi(2)).sum::<f64>().sqrt()
}
fn sub(a: Point, b: Point) -> Point {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}
fn dot(a: Point, b: Point) -> f64 {
    (0..3).map(|i| a[i] * b[i]).sum()
}
fn cross(a: Point, b: Point) -> Point {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}
fn norm(a: Point) -> Result<Point, &'static str> {
    let n = dot(a, a).sqrt();
    if !n.is_finite() || n < 1e-9 {
        return Err("DEGENERATE_AXIS");
    }
    Ok(a.map(|x| x / n))
}

#[derive(Clone, Debug)]
pub struct Candidate {
    pub id: usize,
    pub point: Point,
    pub admissible: bool,
}

pub fn grid(inner: Point, outer: Point, reference: Point) -> Result<Vec<Candidate>, &'static str> {
    if !inner
        .iter()
        .chain(outer.iter())
        .chain(reference.iter())
        .all(|x| x.is_finite())
    {
        return Err("NONFINITE_GEOMETRY");
    }
    let z = norm(sub(outer, inner))?;
    let v = sub(reference, inner);
    let u = norm(std::array::from_fn(|i| v[i] - dot(v, z) * z[i]))?;
    let w = cross(z, u);
    let length = distance(inner, outer);
    let offsets = [(0.0, 0.0), (1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0)];
    let mut result = Vec::new();
    for i in 0..32 {
        let t = -2.0 + (length + 4.0) * (i as f64) / 31.0;
        for (j, (x, y)) in offsets.iter().enumerate() {
            result.push(Candidate {
                id: i * 5 + j,
                point: std::array::from_fn(|k| inner[k] + t * z[k] + x * u[k] + y * w[k]),
                admissible: true,
            });
        }
    }
    Ok(result)
}

pub fn neighbors(id: usize) -> Vec<usize> {
    let a = id / 5;
    let r = id % 5;
    let mut n = Vec::new();
    if a > 0 {
        n.push(id - 5)
    }
    if a < 31 {
        n.push(id + 5)
    }
    if r == 0 {
        for x in 1..5 {
            n.push(a * 5 + x)
        }
    } else {
        n.push(a * 5)
    }
    n.sort();
    n
}

#[derive(Clone, Copy, Debug)]
pub enum Method {
    Exhaustive,
    Random,
    SpaceFilling,
    Omega,
}
pub const METHODS: [Method; 4] = [
    Method::Exhaustive,
    Method::Random,
    Method::SpaceFilling,
    Method::Omega,
];
impl Method {
    pub fn name(self) -> &'static str {
        match self {
            Self::Exhaustive => "exhaustive",
            Self::Random => "random",
            Self::SpaceFilling => "space_filling",
            Self::Omega => "omega",
        }
    }
}
fn random(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

/// The policy sees coordinates and its own observations, never the energy table.
pub fn search(
    candidates: &[Candidate],
    method: Method,
    seed: u64,
    mut query: impl FnMut(usize) -> Option<f64>,
) -> Result<Vec<(usize, Option<f64>)>, &'static str> {
    if candidates.len() != 160
        || candidates
            .iter()
            .enumerate()
            .any(|(i, c)| c.id != i || c.point.iter().any(|v| !v.is_finite()))
    {
        return Err("CANDIDATE_BOUNDARY_INVALID");
    }
    let mut remaining: Vec<usize> = candidates
        .iter()
        .filter(|c| c.admissible)
        .map(|c| c.id)
        .collect();
    let mut rng = seed.wrapping_add(0x9e3779b97f4a7c15);
    let mut observed: Vec<(usize, Option<f64>)> = Vec::new();
    let mut frontier: BTreeMap<usize, f64> = BTreeMap::new();
    while !remaining.is_empty() {
        let chosen = match method {
            Method::Exhaustive => remaining[0],
            Method::Random => remaining[(random(&mut rng) as usize) % remaining.len()],
            Method::SpaceFilling | Method::Omega => {
                if observed.is_empty() {
                    remaining[(random(&mut rng) as usize) % remaining.len()]
                } else if matches!(method, Method::Omega) && !frontier.is_empty() {
                    *frontier
                        .iter()
                        .min_by(|(ia, a), (ib, b)| a.total_cmp(b).then(ia.cmp(ib)))
                        .unwrap()
                        .0
                } else {
                    *remaining
                        .iter()
                        .max_by(|&&a, &&b| {
                            let nearest = |id: usize| {
                                observed
                                    .iter()
                                    .map(|(old, _)| {
                                        distance(candidates[id].point, candidates[*old].point)
                                    })
                                    .fold(f64::INFINITY, f64::min)
                            };
                            nearest(a).total_cmp(&nearest(b)).then(b.cmp(&a))
                        })
                        .unwrap()
                }
            }
        };
        remaining.retain(|&id| id != chosen);
        frontier.remove(&chosen);
        let value = query(chosen).filter(|e| e.is_finite());
        observed.push((chosen, value));
        if matches!(method, Method::Omega) {
            for neighbor in neighbors(chosen) {
                if remaining.contains(&neighbor) {
                    let priority = value.unwrap_or(f64::INFINITY);
                    frontier
                        .entry(neighbor)
                        .and_modify(|p| *p = p.min(priority))
                        .or_insert(priority);
                }
            }
        }
    }
    Ok(observed)
}

pub fn distinct_basins(candidates: &[Candidate], energies: &[Option<f64>]) -> Vec<usize> {
    let mut minima: Vec<_> = (0..candidates.len())
        .filter(|&i| {
            energies[i].is_some()
                && neighbors(i)
                    .iter()
                    .all(|&j| energies[j].map_or(true, |v| v >= energies[i].unwrap()))
        })
        .collect();
    minima.sort_by(|&a, &b| {
        energies[a]
            .unwrap()
            .total_cmp(&energies[b].unwrap())
            .then(a.cmp(&b))
    });
    let mut result: Vec<usize> = Vec::new();
    for i in minima {
        if result
            .iter()
            .all(|&j| distance(candidates[i].point, candidates[j].point) >= 1.0)
        {
            result.push(i);
            if result.len() == 3 {
                break;
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn grid_has_units_order_and_boundary() {
        let g = grid([0., 0., 0.], [0., 0., 10.], [1., 0., 0.]).unwrap();
        assert_eq!(g.len(), 160);
        assert_eq!(g[0].point, [0., 0., -2.]);
        assert_eq!(g[155].point, [0., 0., 12.]);
        assert_eq!(g[1].point, [1., 0., -2.]);
        assert!(grid([0.; 3], [0.; 3], [1.; 3]).is_err());
    }
    #[test]
    fn neighbors_are_symmetric_and_bounded() {
        for i in 0..160 {
            for j in neighbors(i) {
                assert!(j < 160);
                assert!(neighbors(j).contains(&i));
            }
        }
    }
    #[test]
    fn all_methods_count_failures_and_consume_each_admissible_once() {
        let mut g = grid([0.; 3], [0., 0., 10.], [1., 0., 0.]).unwrap();
        g[3].admissible = false;
        for method in METHODS {
            let mut count = 0;
            let t = search(&g, method, 7, |i| {
                count += 1;
                if i % 7 == 0 {
                    None
                } else {
                    Some(i as f64)
                }
            })
            .unwrap();
            assert_eq!(count, 159);
            let mut ids: Vec<_> = t.iter().map(|r| r.0).collect();
            ids.sort();
            ids.dedup();
            assert_eq!(ids.len(), 159);
            assert!(!ids.contains(&3));
            assert!(t.iter().any(|r| r.1.is_none()));
        }
    }
    #[test]
    fn unseen_values_do_not_choose_the_first_query() {
        let g = grid([0.; 3], [0., 0., 10.], [1., 0., 0.]).unwrap();
        for m in METHODS {
            let a = search(&g, m, 4, |i| Some(i as f64)).unwrap();
            let b = search(&g, m, 4, |i| Some(-(i as f64))).unwrap();
            assert_eq!(a[0].0, b[0].0);
            assert_eq!(a, search(&g, m, 4, |i| Some(i as f64)).unwrap());
        }
    }
    #[test]
    fn no_basins_without_converged_values() {
        let g = grid([0.; 3], [0., 0., 10.], [1., 0., 0.]).unwrap();
        assert!(distinct_basins(&g, &vec![None; 160]).is_empty());
    }
}
