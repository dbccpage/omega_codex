//! Exact rational checks for the 3/5 Lorentz boost and the two clock histories.

use num_traits::Signed;
use omega_codex_kernels::wdp::{chapters::duration_sum, rat, rint, Rat};

type Coordinates = (Rat, Rat);

fn boost((t, x): &Coordinates) -> Coordinates {
    (
        (rint(5) * t - rint(3) * x) / rint(4),
        (rint(5) * x - rint(3) * t) / rint(4),
    )
}

fn squared_interval((t, x): &Coordinates) -> Rat {
    t * t - x * x
}

fn proper_time(events: &[Coordinates], leg_times: &[Rat]) -> Rat {
    assert_eq!(events.len(), leg_times.len() + 1);
    for (endpoints, elapsed) in events.windows(2).zip(leg_times) {
        let (start, end) = (&endpoints[0], &endpoints[1]);
        let displacement = (&end.0 - &start.0, &end.1 - &start.1);
        assert!(displacement.0.is_positive());
        assert!(elapsed.is_positive());
        assert_eq!(squared_interval(&displacement), elapsed * elapsed);
    }
    duration_sum(leg_times).unwrap()
}

#[test]
fn boost_preserves_interval_on_rational_displacements() {
    let simultaneous = (rint(0), rint(4));
    assert_eq!(boost(&simultaneous), (rint(-3), rint(5)));
    assert_eq!(squared_interval(&boost(&simultaneous)), rint(-16));

    for t in -6..=6 {
        for x in -6..=6 {
            let displacement = (rat(t, 3), rat(x, 5));
            assert_eq!(
                squared_interval(&boost(&displacement)),
                squared_interval(&displacement),
                "displacement {displacement:?}"
            );
        }
    }
}

#[test]
fn proper_times_are_ten_and_eight_in_both_frames() {
    let start = (rint(0), rint(0));
    let finish = (rint(10), rint(0));
    let direct = [start.clone(), finish.clone()];
    let detour = [start, (rint(5), rint(3)), finish];
    let boosted_direct = direct.each_ref().map(boost);
    let boosted_detour = detour.each_ref().map(boost);

    assert_eq!(boosted_direct[0], boosted_detour[0]);
    assert_eq!(boosted_direct[1], boosted_detour[2]);
    assert_eq!(
        boosted_detour,
        [
            (rint(0), rint(0)),
            (rint(4), rint(0)),
            (rat(25, 2), rat(-15, 2))
        ]
    );

    for (direct, detour) in [(&direct, &detour), (&boosted_direct, &boosted_detour)] {
        assert_eq!(proper_time(direct, &[rint(10)]), rint(10));
        assert_eq!(proper_time(detour, &[rint(4), rint(4)]), rint(8));
    }
}
