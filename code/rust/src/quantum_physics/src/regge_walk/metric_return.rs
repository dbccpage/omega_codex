//! The same closed six-sector hinge can carry trivial transport or an order-two
//! return. The inputs below are shared squared edge lengths.
use omega_general_relativity::hinge::certified_dihedral::{
    deficit_enclosure, DeficitEnclosure, GeometryError, MetricHingeStar,
};
pub use omega_general_relativity::hinge::metric_hinge_transport::Orientation;
use omega_general_relativity::hinge::metric_hinge_transport::{MetricHingeTransport, TransportError};
use engine_number_theory::rational::{ri, rq, Rational};
use std::collections::BTreeMap;

fn metric_star(
    valence: usize,
    squared: impl Fn(usize, usize, usize) -> Rational,
) -> Result<MetricHingeStar, GeometryError> {
    let hinge = [0, 1, 2];
    let ring: Vec<_> = (3..3 + valence).collect();
    let mut edges = BTreeMap::new();
    for (i, &vertex) in ring.iter().enumerate() {
        let simplex = [0, 1, 2, vertex, ring[(i + 1) % valence]];
        for (a, &u) in simplex.iter().enumerate() {
            for (b, &v) in simplex.iter().enumerate().skip(a + 1) {
                let edge = (u.min(v), u.max(v));
                let length = squared(i, a, b);
                if edges
                    .insert(edge, length.clone())
                    .is_some_and(|prior| prior != length)
                {
                    return Err(GeometryError::Input);
                }
            }
        }
    }
    MetricHingeStar::new(hinge, ring, edges)
}

/// Enclose the last regular-star deficit from its metric with rational endpoints.
pub fn regular_five_deficit() -> Result<DeficitEnclosure, GeometryError> {
    deficit_enclosure(&metric_star(5, |_, _, _| ri(1))?, &rq(1, 100_000))
}

/// At vertex 0 the two hinge legs and both off-hinge legs have unit length.
/// Edges between their tips have squared length 2 except for each link edge,
/// whose squared length is supplied. Schur projection recovers its normal angle.
pub fn six_sector_transport(
    link_squares: [Rational; 6],
) -> Result<MetricHingeTransport, TransportError> {
    let star = metric_star(link_squares.len(), |i, a, b| match (a, b) {
        (0, _) => ri(1),
        (3, 4) => link_squares[i].clone(),
        _ => ri(2),
    })?;
    MetricHingeTransport::new(&star, &rq(1, 100_000))
}

#[cfg(test)]
mod tests {
    use super::*;
    use omega_general_relativity::hinge::certified_dihedral::DeficitSign;
    use linear_algebra::regge_exact::So4;

    #[test]
    fn regular_deficit_is_separated_from_zero_by_rational_bounds() {
        let result = regular_five_deficit().unwrap();
        assert_eq!(result.angles().len(), 5);
        assert!(result.bounds().lo() > &rq(-308, 1000));
        assert!(result.bounds().hi() < &rq(-307, 1000));
        assert!(result.bounds().diam() <= rq(1, 100_000));
        let replay =
            Rational::from_float(super::super::regular_hinges(5, 1.0).unwrap().deficits[2])
                .unwrap();
        assert!(result.bounds().lo() <= &replay && &replay <= result.bounds().hi());
    }

    #[test]
    fn the_metric_can_reverse_the_normal_on_the_same_six_sector_link() {
        let flat =
            six_sector_transport([rq(4, 5), rq(2, 5), ri(2), rq(4, 5), rq(2, 5), ri(2)]).unwrap();
        let curved = six_sector_transport(std::array::from_fn(|_| ri(2))).unwrap();
        assert_eq!(
            flat.deficit().source().cycle(),
            curved.deficit().source().cycle()
        );
        let flat_sectors = [(rq(3, 5), rq(4, 5)), (rq(4, 5), rq(3, 5)), (ri(0), ri(1))];
        for (i, rotation) in flat.normal_rotations().iter().enumerate() {
            assert_eq!(rotation, &flat_sectors[i % 3]);
        }
        assert!(curved
            .normal_rotations()
            .iter()
            .all(|r| *r == (ri(0), ri(1))));
        assert_eq!(flat.deficit().sign(), DeficitSign::ContainsZero);
        assert!(matches!(
            curved.deficit().sign(),
            DeficitSign::Negative { .. }
        ));
        let mut half_turn = So4::identity().m;
        half_turn[2][2] = ri(-1);
        half_turn[3][3] = ri(-1);
        let half_turn = So4::try_new(half_turn).unwrap();
        let mut frame = So4::identity().m;
        frame[0][0] = ri(0);
        frame[2][2] = ri(0);
        frame[0][2] = ri(1);
        frame[2][0] = ri(-1);
        let frame = So4::try_new(frame).unwrap();
        let frames: Vec<_> = (0..6)
            .map(|i| {
                if i % 2 == 0 {
                    frame.clone()
                } else {
                    So4::identity()
                }
            })
            .collect();
        for base in 0..6 {
            assert!(flat
                .holonomy(base, Orientation::Forward)
                .unwrap()
                .is_identity());
            let w = curved.holonomy(base, Orientation::Forward).unwrap();
            assert_eq!(w, half_turn);
            let gauged = curved.gauged_holonomy(base, &frames).unwrap();
            assert_eq!(gauged, frames[base].mul(&w).mul(&frames[base].transpose()));
            assert!(!gauged.is_identity());
            assert!(gauged.mul(&gauged).is_identity());
        }
        assert!(six_sector_transport(std::array::from_fn(|_| ri(0))).is_err());
    }
}
