#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Verdict {
    Accept,
    Reject,
    Unresolved,
}

use Verdict::*;

fn strongest(reports: &[usize], values: &[bool], label: usize) -> Verdict {
    let mut verdict = Unresolved;
    for (&report, &value) in reports.iter().zip(values) {
        if report == label {
            let observed = if value { Accept } else { Reject };
            if verdict != Unresolved && verdict != observed {
                return Unresolved;
            }
            verdict = observed;
        }
    }
    verdict
}

fn sound(reports: &[usize], values: &[bool], policy: [Verdict; 2]) -> bool {
    reports.iter().zip(values).all(|(&report, &value)| match policy[report] {
        Accept => value,
        Reject => !value,
        Unresolved => true,
    })
}

#[test]
fn every_sound_policy_is_bounded_on_attained_reports() {
    for report_mask in 0..16 {
        let reports: [usize; 4] = std::array::from_fn(|i| (report_mask >> i) & 1);
        for valid_mask in 0..16 {
            let values: [bool; 4] = std::array::from_fn(|i| valid_mask & (1 << i) != 0);
            let best = std::array::from_fn(|r| strongest(&reports, &values, r));
            assert!(sound(&reports, &values, best));
            for first in [Accept, Reject, Unresolved] {
                for second in [Accept, Reject, Unresolved] {
                    let policy = [first, second];
                    let refines = reports.iter().all(|&r| policy[r] == Unresolved || policy[r] == best[r]);
                    assert_eq!(sound(&reports, &values, policy), refines);
                }
            }
        }
    }
}

#[test]
fn one_mixed_fiber_leaves_only_two_sound_policies() {
    let reports = [0, 0, 1, 1];
    let values = [false, true, true, true];
    let mut policies = Vec::new();
    for first in [Accept, Reject, Unresolved] {
        for second in [Accept, Reject, Unresolved] {
            if sound(&reports, &values, [first, second]) {
                policies.push([first, second]);
            }
        }
    }
    assert_eq!(policies, [[Unresolved, Accept], [Unresolved, Unresolved]]);
}

#[test]
fn unseen_report_is_unconstrained() {
    let reports = [0, 0];
    let values = [true, true];
    for other in [Accept, Reject, Unresolved] {
        assert!(sound(&reports, &values, [Accept, other]));
    }
}
