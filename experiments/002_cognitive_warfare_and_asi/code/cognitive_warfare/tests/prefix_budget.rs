use inquiry_boundary::prefix_budget::{check_prefix_budget, BudgetStep, BudgetViolation};

#[test]
fn finite_checker_matches_local_inequalities_and_all_prefix_bounds() {
    for initial in 0..=3 {
        for encoded in 0..4096 {
            let steps: [BudgetStep; 3] = std::array::from_fn(|k| BudgetStep {
                remaining: (encoded >> (4 * k)) & 3,
                charge: (encoded >> (4 * k + 2)) & 3,
            });
            let mut before = initial;
            let mut cumulative = 0;
            let mut expected = None;
            for (step, after) in steps.into_iter().enumerate() {
                if after.remaining + after.charge > before {
                    expected = Some(BudgetViolation {
                        step,
                        before,
                        after,
                    });
                    break;
                }
                cumulative += after.charge;
                assert!(cumulative + after.remaining <= initial);
                before = after.remaining;
            }
            assert_eq!(
                check_prefix_budget(initial, steps),
                expected.map_or(Ok(cumulative), Err)
            );
        }
    }
}

#[test]
fn handles_empty_trace_interleaved_lifts_and_maximum_budget() {
    assert_eq!(check_prefix_budget(0, []), Ok(0));
    let steps = [(5, false), (4, true), (4, false), (2, true)];
    assert_eq!(
        check_prefix_budget(
            5,
            steps.map(|(remaining, lift)| BudgetStep {
                remaining,
                charge: usize::from(lift),
            })
        ),
        Ok(2)
    );
    let full_charge = BudgetStep {
        remaining: 0,
        charge: usize::MAX,
    };
    assert_eq!(
        check_prefix_budget(usize::MAX, [full_charge]),
        Ok(usize::MAX)
    );
    let overflowing_claim = BudgetStep {
        remaining: usize::MAX,
        charge: 1,
    };
    assert_eq!(
        check_prefix_budget(usize::MAX, [overflowing_claim]),
        Err(BudgetViolation {
            step: 0,
            before: usize::MAX,
            after: overflowing_claim,
        })
    );
}
