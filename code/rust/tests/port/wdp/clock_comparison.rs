//! Exact clock comparison and conditional finite kinematics controls.

use num_traits::Zero;
use omega_codex_kernels::wdp::{
    chapters::duration_sum,
    clock_comparison::{closed_comparison_sum, MatchedReadouts},
    rat, rint, Rat,
};

fn triangle() -> [MatchedReadouts; 3] {
    [
        (0, 1, rat(1, 2), rint(0)),
        (1, 2, rat(4, 3), rint(1)),
        (2, 0, rat(5, 4), rint(1)),
    ]
    .map(
        |(left_clock, right_clock, left_readout, right_readout)| MatchedReadouts {
            left_clock,
            right_clock,
            left_readout,
            right_readout,
        },
    )
}

#[test]
fn clock_pairs_equalize_but_the_triangle_does_not() {
    let records = triangle();
    // In the declared order AB, BC, CA, each clock's two readings advance.
    assert!(records[0].left_readout < records[2].right_readout);
    assert!(records[0].right_readout < records[1].left_readout);
    assert!(records[1].right_readout < records[2].left_readout);
    for edge in &records {
        let corrected_right = &edge.right_readout + edge.offset();
        assert_eq!(edge.left_readout, corrected_right);
        let reverse = edge.reversed();
        assert_eq!(reverse.offset(), -edge.offset());
        assert!(closed_comparison_sum(&[edge.clone(), reverse])
            .unwrap()
            .is_zero());
    }

    let corrections = [
        rint(0),
        records[0].offset(),
        records[0].offset() + records[1].offset(),
    ];
    let (tree_edges, last_edge) = records.split_at(2);
    for edge in tree_edges {
        assert_eq!(
            &edge.left_readout + &corrections[edge.left_clock],
            &edge.right_readout + &corrections[edge.right_clock]
        );
    }
    let closing = &last_edge[0];
    let residual = &closing.left_readout + &corrections[closing.left_clock]
        - (&closing.right_readout + &corrections[closing.right_clock]);
    assert_eq!(residual, rat(13, 12));
    assert_eq!(closed_comparison_sum(&records).unwrap(), residual);
}

#[test]
fn clock_origins_change_offsets_and_preserve_the_closed_sum() {
    let records = triangle();
    let origins = [rat(2, 7), rat(-3, 5), rat(5, 8)];
    let shifted = records.clone().map(|mut edge| {
        edge.left_readout += &origins[edge.left_clock];
        edge.right_readout += &origins[edge.right_clock];
        edge
    });
    assert_ne!(shifted[0].offset(), records[0].offset());
    assert_eq!(closed_comparison_sum(&shifted).unwrap(), rat(13, 12));
    let [ab, bc, ca] = shifted;
    assert_eq!(
        closed_comparison_sum(&[ca.reversed(), bc.reversed(), ab.reversed()]).unwrap(),
        rat(-13, 12)
    );
}

#[test]
fn clock_cycle_check_accepts_exact_data_and_rejects_malformed_walks() {
    let mut records = triangle();
    records[2].right_readout = rat(25, 12);
    assert!(closed_comparison_sum(&records).unwrap().is_zero());
    assert!(closed_comparison_sum(&[]).is_err());
    assert!(closed_comparison_sum(&records[..2]).is_err());
    records.swap(1, 2);
    assert!(closed_comparison_sum(&records).is_err());
}

#[test]
fn declared_minkowski_clock_law_distinguishes_two_histories() {
    // c = 1 and the clock law are supplied for this example.
    let squared_interval = |dt: &Rat, dx: &Rat| dt * dt - dx * dx;
    let direct = rint(10);
    let leg = rint(4);
    assert_eq!(squared_interval(&rint(10), &rint(0)), &direct * &direct);
    for dx in [rint(3), rint(-3)] {
        assert_eq!(squared_interval(&rint(5), &dx), &leg * &leg);
    }
    assert_eq!(duration_sum(&[direct]).unwrap(), rint(10));
    assert_eq!(duration_sum(&[leg.clone(), leg]).unwrap(), rint(8));

    // Exact frame change of a simultaneous separation (dt, dx) = (0, 4).
    let (dt, dx) = (rint(0), rint(4));
    let boosted_dt = (rint(5) * &dt - rint(3) * &dx) / rint(4);
    let boosted_dx = (rint(5) * &dx - rint(3) * &dt) / rint(4);
    assert_eq!(boosted_dt, rint(-3));
    assert_eq!(
        squared_interval(&boosted_dt, &boosted_dx),
        squared_interval(&dt, &dx)
    );
}
