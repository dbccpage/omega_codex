//! TFQ-0323 to TFQ-0325. Encode (visible, hidden) as 2 * visible + hidden.

use std::collections::BTreeMap;

use omega_codex_kernels::wdp::chapters::ch16_spatial_curvature::function_descends_obstruction;

fn report(state: usize) -> usize {
    state / 2
}

#[test]
fn split_quotient_unique_dynamics() {
    let states = [0_i64, 1, 2, 3];
    let reports = states
        .map(|x| (x, report(x as usize)))
        .into_iter()
        .collect();
    let mut unique_count = 0;
    for code in 0_usize..256 {
        // Four base-four digits enumerate all dynamics on the four states.
        let dynamics = [0, 1, 2, 3].map(|x| (code >> (2 * x)) & 3);
        let target = states
            .map(|x| (x, report(dynamics[x as usize])))
            .into_iter()
            .collect();
        let (congruent, _) = function_descends_obstruction(&states, &reports, &target).unwrap();
        let agrees = |map: &[usize; 2]| (0..4).all(|x| map[report(x)] == report(dynamics[x]));
        let candidates = [[0, 0], [0, 1], [1, 0], [1, 1]];
        let extensions: Vec<_> = candidates.into_iter().filter(agrees).collect();
        assert_eq!(extensions.len(), usize::from(congruent));
        unique_count += extensions.len();

        // Pick either representative in each fiber, independently.
        for section in [[0, 2], [0, 3], [1, 2], [1, 3]] {
            assert_eq!(section.map(report), [0, 1]);
            let selected = section.map(|x| report(dynamics[x]));
            assert_eq!(agrees(&selected), congruent);
            if let Some(total) = extensions.first() {
                assert_eq!(&selected, total);
            }
        }
    }
    assert_eq!(unique_count, 64);
}

#[test]
fn hidden_toggle_and_leak() {
    let section = |visible| 2 * visible;
    let toggle = |state: usize| state ^ 1;
    let leak = |state: usize| 3 * (state % 2);
    for x in 0..4 {
        // Toggling escapes the section while the projected dynamics is identity.
        assert_eq!(report(toggle(x)), report(x));
        let after = toggle(section(report(x)));
        let reselected = section(report(after));
        assert_ne!(after, reselected);
        assert_eq!(report(after), report(reselected));
        // Both section points conceal the leak. Their fiber mates reveal it.
        assert_eq!(report(leak(section(report(x)))), 0);
        assert_eq!(report(leak(x)), x % 2);
    }
}

#[test]
fn agreement_on_a_proper_image_has_two_total_extensions() {
    // Unit → Bool observes only false. Both total Bool maps with false ↦ false agree.
    let (descends, _) = function_descends_obstruction(
        &[0],
        &BTreeMap::from([(0, false)]),
        &BTreeMap::from([(0, false)]),
    )
    .unwrap();
    assert!(descends);
    let agreeing: Vec<_> = [[false, false], [false, true], [true, false], [true, true]]
        .into_iter()
        .filter(|map| !map[0])
        .collect();
    assert_eq!(agreeing, [[false, false], [false, true]]);
}
