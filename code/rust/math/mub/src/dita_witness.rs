//! Quantitative cross-overlap witnesses on the deposited Fourier–Diţă labels.
//! The ray-to-label traversal is checked separately by `verify_dita_torus_global_cover`.

use crate::n6_cover::cover_tree::{
    verify_cover_tree, CertWitness, CoverError, CoverNode, ExactCoverTreeV1, ExactRat, RatBox,
    RatInterval, WitnessTag,
};
use crate::n6_cover::dita_torus_global::full_dita_domain;
use num_rational::BigRational;
use rayon::prelude::*;

const TURN: i32 = 1024;
const SCALE: i64 = 1 << 28;
const UNBIASED_SQUARE: i64 = 6 * SCALE * SCALE;
const NORMALIZATION: i64 = 36 * SCALE * SCALE;
pub const GAP_DENOMINATOR: i64 = 40_000;
type Interval = (i64, i64);
type GridBox = [(i32, i32); 5];

/// Outward integer bounds from cos(x/2) = sqrt((1 + cos x)/2) in the first quadrant.
fn cos_point(k: i32) -> Interval {
    match k.rem_euclid(TURN) {
        0 => (SCALE, SCALE),
        256 => (0, 0),
        512 => (-SCALE, -SCALE),
        k if k > 512 => cos_point(TURN - k),
        k if k > 256 => {
            let (lo, hi) = cos_point(512 - k);
            (-hi, -lo)
        }
        k => {
            let (lo, hi) = cos_point(2 * k);
            let square_hi = (SCALE + hi) * (SCALE / 2);
            let hi = square_hi.isqrt();
            let lo = ((SCALE + lo) * (SCALE / 2)).isqrt();
            (lo, hi + i64::from(hi * hi < square_hi))
        }
    }
}

fn cos_interval(table: &[Interval], lo: i32, hi: i32) -> Interval {
    let a = table[lo.rem_euclid(TURN) as usize];
    let b = table[hi.rem_euclid(TURN) as usize];
    let lower = if lo + (TURN / 2 - lo).rem_euclid(TURN) <= hi {
        -SCALE
    } else {
        a.0.min(b.0)
    };
    let upper = if lo + (-lo).rem_euclid(TURN) <= hi {
        SCALE
    } else {
        a.1.max(b.1)
    };
    (lower, upper)
}

fn square_bounds((lo, hi): Interval) -> Interval {
    (0.max(lo).max(-hi).pow(2), lo.abs().max(hi.abs()).pow(2))
}

fn overlap_square(table: &[Interval], left: &GridBox, right: &GridBox) -> Interval {
    let (mut real, mut imag) = ((SCALE, SCALE), (0, 0));
    for ((a, b), (c, d)) in left.iter().zip(right) {
        let (lo, hi) = (c - b, d - a);
        let re = cos_interval(table, lo, hi);
        let im = cos_interval(table, lo - TURN / 4, hi - TURN / 4);
        real = (real.0 + re.0, real.1 + re.1);
        imag = (imag.0 + im.0, imag.1 + im.1);
    }
    // Each component is bounded by 6 * SCALE, so even 72 * SCALE^2 fits in i64.
    let re = square_bounds(real);
    let im = square_bounds(imag);
    (re.0 + im.0, re.1 + im.1)
}

fn invalid(detail: impl Into<String>) -> CoverError {
    CoverError::InvalidWitness {
        tag: WitnessTag::QuartetBipartiteCliqueExclusion,
        detail: detail.into(),
    }
}

fn grid_endpoint(value: BigRational) -> Result<i32, CoverError> {
    let scaled = value * num_bigint::BigInt::from(TURN);
    if scaled.is_integer() {
        if let Ok(index @ 0..=TURN) = i32::try_from(scaled.to_integer()) {
            return Ok(index);
        }
    }
    Err(invalid("phase endpoint must be on the closed 1/1024-turn grid"))
}

fn grid_box(label: &RatBox) -> Result<GridBox, CoverError> {
    let mut grid = [(0, 0); 5];
    let bounds = label.to_big_bounds()?;
    if bounds.len() != grid.len() {
        return Err(invalid("expected five dephased phase ranges"));
    }
    for (slot, (lo, hi)) in grid.iter_mut().zip(bounds) {
        *slot = (grid_endpoint(lo)?, grid_endpoint(hi)?);
    }
    Ok(grid)
}

struct Tile<'a> {
    bounds: [(BigRational, BigRational); 2],
    labels: &'a [RatBox],
    orthogonal: Vec<bool>,
    compatible: Vec<bool>,
    omitted_unbiased: usize,
    minimum_gap: i64,
}

fn adjacency(size: usize, edges: &[(usize, usize)]) -> Vec<bool> {
    let mut mask = vec![false; size * size];
    for &(u, v) in edges {
        mask[u * size + v] = true;
        mask[v * size + u] = true;
    }
    mask
}

fn check_tile<'a>(
    table: &[Interval],
    bounds: &[RatInterval],
    witness: &'a CertWitness,
) -> Result<Tile<'a>, CoverError> {
    let CertWitness::Bipartite6Clique { labels, ortho_edges, unbiased_edges, .. } = witness else {
        return Err(invalid("expected a bipartite-clique witness"));
    };
    let ranges = labels.iter().map(grid_box).collect::<Result<Vec<_>, _>>()?;
    let size = ranges.len();
    let orthogonal = adjacency(size, ortho_edges);
    let compatible = adjacency(size, unbiased_edges);
    let mut omitted_unbiased = 0;
    let mut minimum_gap = i64::MAX;
    for (u, left) in ranges.iter().enumerate() {
        for (v, right) in ranges.iter().enumerate().skip(u) {
            if compatible[u * size + v] {
                continue;
            }
            let (lo, hi) = overlap_square(table, left, right);
            let gap = (lo - UNBIASED_SQUARE).max(UNBIASED_SQUARE - hi);
            if i128::from(gap) * i128::from(GAP_DENOMINATOR) <= i128::from(NORMALIZATION) {
                return Err(invalid(format!("labels ({u}, {v}) do not clear 1/{GAP_DENOMINATOR}")));
            }
            omitted_unbiased += 1;
            minimum_gap = minimum_gap.min(gap);
        }
    }
    Ok(Tile {
        bounds: [bounds[0].to_big_rationals(0)?, bounds[1].to_big_rationals(1)?],
        labels,
        orthogonal,
        compatible,
        omitted_unbiased,
        minimum_gap,
    })
}

/// Graph and strict-gap verification. Active tiles are indexed in left-first tree order.
pub struct DitaWitnesses<'a> {
    tiles: Vec<Tile<'a>>,
    pub exterior_tiles: usize,
    pub label_pairs: usize,
    pub omitted_unbiased: usize,
    pub minimum_gap: ExactRat,
}

impl<'a> DitaWitnesses<'a> {
    pub fn active_tiles(&self) -> usize {
        self.tiles.len()
    }

    /// Parameters are turns in the closed fundamental triangle. On a split
    /// boundary the first covering active tile suffices.
    pub fn active_tile_for(&self, a: &BigRational, b: &BigRational) -> Option<usize> {
        let zero = BigRational::from_integer(0.into());
        let sixth = BigRational::new(1.into(), 6.into());
        if a > &zero || a + b < zero || b - a > sixth {
            return None;
        }
        self.tiles.iter().position(|tile| {
            tile.bounds.iter().zip([a, b]).all(|((lo, hi), t)| lo <= t && t <= hi)
        })
    }

    pub fn labels(&self, active_tile: usize) -> Option<&'a [RatBox]> {
        self.tiles.get(active_tile).map(|tile| tile.labels)
    }

    /// Each array is in basis-column order and contains the enclosing label of each ray.
    /// Return the two zero-based column indices of a cross overlap with gap > 1/40000.
    pub fn cross_indices(
        &self,
        active_tile: usize,
        left: [usize; 6],
        right: [usize; 6],
    ) -> Result<(usize, usize), CoverError> {
        let tile = self.tiles.get(active_tile).ok_or_else(|| invalid("no such active tile"))?;
        let size = tile.labels.len();
        for basis in [left, right] {
            if basis.iter().any(|&u| u >= size) {
                return Err(invalid("candidate label is outside the tile"));
            }
            for (i, &u) in basis.iter().enumerate() {
                if basis[i + 1..].iter().any(|&v| !tile.orthogonal[u * size + v]) {
                    return Err(invalid("candidate labels do not form an orthogonality clique"));
                }
            }
        }
        for (i, u) in left.into_iter().enumerate() {
            for (j, v) in right.into_iter().enumerate() {
                if !tile.compatible[u * size + v] {
                    return Ok((i, j));
                }
            }
        }
        Err(CoverError::Bipartite6CliqueFound)
    }
}

fn collect_active<'a>(
    node: &'a CoverNode,
    active: &mut Vec<(&'a [RatInterval], &'a CertWitness)>,
) -> Result<(), CoverError> {
    match node {
        CoverNode::Split { left, right, .. } => {
            collect_active(left, active)?;
            collect_active(right, active)
        }
        CoverNode::Leaf { tag: WitnessTag::TriangleExterior, .. } => Ok(()),
        CoverNode::Leaf { tag: WitnessTag::QuartetBipartiteCliqueExclusion, box_bounds, witness, .. } => {
            active.push((box_bounds, witness));
            Ok(())
        }
        CoverNode::Leaf { .. } => Err(invalid("unexpected Fourier witness tag")),
    }
}

/// Independently verify the full parameter partition, every deposited clique exclusion and the
/// quantitative gap for every omitted possible-unbiased edge, including the diagonal.
pub fn verify_dita_witnesses(cert: &ExactCoverTreeV1) -> Result<DitaWitnesses<'_>, CoverError> {
    if cert.domain != full_dita_domain() {
        return Err(CoverError::BoxMismatch);
    }
    check_witness_tree(cert)
}

fn check_witness_tree(cert: &ExactCoverTreeV1) -> Result<DitaWitnesses<'_>, CoverError> {
    let receipt = verify_cover_tree(cert)?;
    let mut active = Vec::new();
    collect_active(&cert.tree, &mut active)?;
    let table: Vec<_> = (0..TURN).map(cos_point).collect();
    let tiles = active.par_iter().map(|(bounds, w)| check_tile(&table, bounds, w)).collect::<Result<Vec<_>, _>>()?;
    let minimum = tiles.iter().map(|tile| tile.minimum_gap).min().ok_or_else(|| invalid("empty active cover"))?;
    Ok(DitaWitnesses {
        exterior_tiles: receipt.leaf_count - tiles.len(),
        label_pairs: tiles.iter().map(|t| t.labels.len() * (t.labels.len() + 1) / 2).sum(),
        omitted_unbiased: tiles.iter().map(|t| t.omitted_unbiased).sum(),
        minimum_gap: ExactRat::from_i64(minimum, NORMALIZATION)?,
        tiles,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn returns_columns_for_two_concrete_fourier_completions() {
        let cert = ExactCoverTreeV1::from_json(include_str!("../tests/fixtures/dita_fourier_tile.json")).unwrap();
        let witnesses = check_witness_tree(&cert).unwrap();
        let center = BigRational::from_integer(0.into());
        let tile_index = witnesses.active_tile_for(&center, &center).unwrap();
        let tile = &witnesses.tiles[tile_index];
        let n = tile.labels.len();
        // Tensor the Pauli Y eigenbasis with qutrit chirps t = 1 and t = 2.
        // The qubit is unbiased to Z and X. The qutrit bases are unbiased to
        // the coordinate and Fourier bases by the order-three Gauss sum.
        let completion = |t: usize| {
            std::array::from_fn(|col| {
                let qubit = 3 + 6 * (col / 3);
                let phases: [BigRational; 5] = std::array::from_fn(|k| {
                    let row = k + 1;
                    let r = row % 3;
                    let turn = (qubit * (row / 3) + 4 * r * (t * r + col % 3)) % 12;
                    BigRational::new(turn.into(), 12.into())
                });
                tile.labels.iter().position(|label| {
                    label.to_big_bounds().unwrap().into_iter().zip(&phases)
                        .all(|((lo, hi), value)| &lo <= value && value <= &hi)
                }).unwrap()
            })
        };
        let left = completion(1);
        let right = completion(2);
        let (i, j) = witnesses.cross_indices(tile_index, left, right).unwrap();
        assert!(!tile.compatible[left[i] * n + right[j]]);
        assert!(witnesses.cross_indices(tile_index, [n; 6], right).is_err());
        assert!(witnesses.cross_indices(tile_index, [left[0]; 6], right).is_err());
    }
}
