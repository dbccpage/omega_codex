use inquiry_boundary::cochain_exactness::{
    coboundary, delivery_defect, rewiring_defects, solve, verify, DeliveryError, Edge,
    EdgeExactness, InvalidEdge, RewiringError,
};
use num_rational::BigRational;

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}

fn edge(from: usize, to: usize, n: i64, d: i64) -> Edge {
    Edge {
        from,
        to,
        value: q(n, d),
    }
}

#[test]
fn attachments_can_expose_or_preserve_closure_with_the_same_edge_values() {
    let before: &[&[usize]] = &[&[0, 1, 2]];
    let values = |edge: &[usize]| Some(q(i64::from(edge == [1, 3]), 1));
    let after: &[&[usize]] = &[&[0, 1, 2], &[0, 2, 3], &[0, 1, 3]];
    let audited = rewiring_defects(before, after, values, values).unwrap();
    assert_eq!(audited[0].change(), Some(q(0, 1)));
    assert_eq!(audited[1].change(), None);
    assert_eq!(audited[1].current, q(0, 1));
    assert_eq!(audited[2].previous, None);
    assert_eq!(audited[2].current, q(1, 1));
    assert!(rewiring_defects(before, &[], |_| None, |_| None)
        .unwrap()
        .is_empty());
}

#[test]
fn retained_cells_account_for_cochain_change_and_require_both_snapshots() {
    let before: &[&[usize]] = &[&[0, 1, 2], &[0, 2, 4]];
    let after: &[&[usize]] = &[&[0, 1, 2], &[1, 2, 3]];
    let previous = |edge: &[usize]| (!edge.contains(&4)).then(|| q(0, 1));
    let current = |edge: &[usize]| Some(q(i64::from(edge == [0, 2]), 3));
    let audited = rewiring_defects(before, after, previous, current).unwrap();
    assert_eq!(audited[0].change(), Some(q(-1, 3)));
    assert_eq!(audited[1].change(), None);
    assert_eq!(audited[1].current, q(0, 1));
    assert_eq!(
        rewiring_defects(before, after, |_| None, current),
        Err(RewiringError::MissingPreviousFace { cell: 0 })
    );
    assert_eq!(
        rewiring_defects(before, after, previous, |edge| (!edge.contains(&3))
            .then(|| q(0, 1))),
        Err(RewiringError::MissingCurrentFace { cell: 1 })
    );
}

#[test]
fn an_exact_cochain_stays_closed_on_new_simplices() {
    let potential = |vertex: usize| q([1, -7, 8, 2][vertex], 3);
    let values = |edge: &[usize]| Some(potential(edge[1]) - potential(edge[0]));
    let audited =
        rewiring_defects(&[&[0, 1, 2]], &[&[3, 2, 1], &[0, 3, 1]], values, values).unwrap();
    assert!(audited
        .iter()
        .all(|cell| cell.previous.is_none() && cell.current == q(0, 1)));
}

#[test]
fn delayed_faces_can_cancel_or_create_a_defect() {
    let triangle = [0, 1, 2];
    let value = |time, face: &[usize]| Some(q(if face[0] == 0 { time as i64 } else { 0 }, 5));
    let held_both = |face: &[usize]| Some(usize::from(face[0] != 0));
    let held_one = |face: &[usize]| Some(usize::from(face != [0, 1]));
    let cancelled = delivery_defect(&triangle, 1, held_both, value).unwrap();
    assert_ne!(value(0, &[0, 1]), value(1, &[0, 1]));
    assert_ne!(value(0, &[0, 2]), value(1, &[0, 2]));
    assert_eq!(cancelled.live, q(0, 1));
    assert_eq!(cancelled.delivered, q(0, 1));
    let single = delivery_defect(&triangle, 1, held_one, value).unwrap();
    assert_eq!(single.delivered, q(-1, 5));
    assert_eq!(single.change(), q(-1, 5));

    let steady = |_: usize, face: &[usize]| value(1, face);
    for (tick, time) in [(1, 0), (2, 0), (3, 2), (4, 1)] {
        let report = delivery_defect(&triangle, tick, |_| Some(time), steady).unwrap();
        assert_eq!(report.live, report.delivered);
    }
}

#[test]
fn delivery_change_matches_the_signed_mismatch_across_dimensions() {
    let simplex = [7, 0, 3, 1, 9, 2];
    for size in 2..=simplex.len() {
        for live in 0..=8 {
            let time = |face: &[usize]| (face.iter().sum::<usize>() + live) % (live + 1);
            let value = |tick, face: &[usize]| {
                let key = face.iter().fold(0_i64, |acc, &v| acc * 3 + v as i64);
                Some(q(key * (tick as i64 + 1), 2 + key.rem_euclid(7)))
            };
            let report = delivery_defect(&simplex[..size], live, |f| Some(time(f)), value).unwrap();
            let difference = coboundary(&simplex[..size], |f| {
                Some(value(time(f), f)? - value(live, f)?)
            });
            assert_eq!(Some(report.change()), difference);
        }
    }
}

#[test]
fn delivery_checks_causality_and_missing_inputs() {
    let triangle = [0, 1, 2];
    assert_eq!(
        delivery_defect(&triangle, 1, |_| Some(2), |_, _| Some(q(0, 1))),
        Err(DeliveryError::FutureTimestamp {
            delivered_time: 2,
            live_time: 1
        })
    );
    assert_eq!(
        delivery_defect(&triangle, 1, |_| None, |_, _| Some(q(0, 1))),
        Err(DeliveryError::MissingTimestamp)
    );
    assert_eq!(
        delivery_defect(
            &triangle,
            1,
            |_| Some(0),
            |time, _| (time == 1).then(|| q(0, 1))
        ),
        Err(DeliveryError::MissingValue { time: 0 })
    );
}

#[test]
fn double_coboundary_cancels_for_rational_face_values() {
    let simplex = [0, 1, 2, 3, 4, 5, 6, 7];
    for size in 2..=simplex.len() {
        for offset in -3..=3 {
            let value = |face: &[usize]| {
                let key = face.iter().fold(offset, |acc, &v| 3 * acc + v as i64 + 1);
                Some(q(key, 2 + key.rem_euclid(13)))
            };
            assert_eq!(
                coboundary(&simplex[..size], |face| coboundary(face, value)),
                Some(q(0, 1))
            );
        }
    }
    assert_eq!(coboundary(&[0, 1, 2], |_| None), None);
}

#[test]
fn a_closed_cochain_on_a_filled_triangle_and_an_unfilled_cycle_can_be_nonexact() {
    let edges = [
        edge(0, 1, 0, 1),
        edge(0, 2, 0, 1),
        edge(1, 2, 0, 1),
        edge(3, 4, 1, 1),
        edge(4, 5, 0, 1),
        edge(3, 5, 0, 1),
    ];
    let boundary = coboundary(&[0, 1, 2], |face| {
        edges
            .iter()
            .find(|edge| [edge.from, edge.to] == face)
            .map(|edge| edge.value.clone())
    });
    assert_eq!(boundary, Some(q(0, 1)));
    let certificate = solve(6, &edges).unwrap();
    assert_eq!(verify(6, &edges, &certificate), Ok(true));
    let EdgeExactness::NonzeroCycle { start, mut walk } = certificate else {
        panic!("the unfilled cycle has nonzero circulation");
    };
    walk.pop();
    assert_eq!(
        verify(6, &edges, &EdgeExactness::NonzeroCycle { start, walk }),
        Ok(false)
    );
}

#[test]
fn exactness_covers_orientations_parallel_edges_loops_and_isolated_vertices() {
    let edges = [
        edge(2, 1, -3, 2),
        edge(1, 0, -1, 3),
        edge(0, 2, 11, 6),
        edge(2, 2, 0, 1),
    ];
    let valid = solve(4, &edges).unwrap();
    assert_eq!(verify(4, &edges, &valid), Ok(true));
    assert_eq!(
        valid,
        EdgeExactness::Potential(vec![q(0, 1), q(1, 3), q(11, 6), q(0, 1)])
    );
    assert_eq!(
        verify(4, &edges, &EdgeExactness::Potential(vec![q(0, 1); 4])),
        Ok(false)
    );
    for bad_edge in [edge(0, 2, 7, 6), edge(3, 3, 1, 2)] {
        let mut changed = edges.to_vec();
        changed.push(bad_edge);
        let obstruction = solve(4, &changed).unwrap();
        assert!(matches!(obstruction, EdgeExactness::NonzeroCycle { .. }));
        assert_eq!(verify(4, &changed, &obstruction), Ok(true));
    }
    assert_eq!(solve(3, &[edge(1, 3, 1, 2)]), Err(InvalidEdge));
    assert_eq!(solve(0, &[]), Ok(EdgeExactness::Potential(Vec::new())));
}
