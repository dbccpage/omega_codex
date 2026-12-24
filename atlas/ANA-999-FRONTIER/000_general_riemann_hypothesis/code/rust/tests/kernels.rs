use rh_kernels::{cubic_bspline_centered, first_feasible_panel, PanelSearchError};

#[test]
fn least_panel_agrees_with_an_exhaustive_grid_scan() {
    for step in 1..=3 {
        for lower in 1..=9 {
            for upper in lower..=13 {
                let grid: Vec<_> = (lower..=upper).filter(|n| n % step == 0).collect();
                for threshold in 0..=15 {
                    let result =
                        first_feasible_panel(lower, upper, step, "scan", |n| n >= threshold);
                    let expected = match grid.iter().find(|&&n| n >= threshold) {
                        Some(&n) => Ok(n),
                        None => match grid.last() {
                            Some(&last) => Err(PanelSearchError::Exhausted {
                                label: "scan",
                                lower,
                                upper,
                                step,
                                last_checked: last,
                            }),
                            None => Err(PanelSearchError::EmptyGrid),
                        },
                    };
                    assert_eq!(
                        result, expected,
                        "grid {lower}..={upper}/{step}, threshold {threshold}"
                    );
                }
            }
        }
    }
}

#[test]
fn invalid_or_empty_grids_do_not_call_the_predicate() {
    for (lower, upper, step, error) in [
        (0, 4, 1, PanelSearchError::InvalidBounds),
        (5, 4, 1, PanelSearchError::InvalidBounds),
        (1, 4, 0, PanelSearchError::InvalidBounds),
        (3, 3, 2, PanelSearchError::EmptyGrid),
    ] {
        assert_eq!(
            first_feasible_panel(lower, upper, step, "invalid", |_| panic!("no grid")),
            Err(error)
        );
    }
}

#[test]
fn checks_the_upper_bracket_and_rechecks_the_selected_point() {
    let mut calls = Vec::new();
    let result = first_feasible_panel(2, 9, 2, "bracket", |n| {
        calls.push(n);
        false
    });
    assert_eq!(calls, [8]);
    assert_eq!(
        result.unwrap_err().to_string(),
        "bracket: EXHAUSTED within [2, 9] step=2; no feasible upper bracket at last_checked=8"
    );

    calls.clear();
    let result = first_feasible_panel(2, 2, 1, "changed", |n| {
        calls.push(n);
        calls.len() == 1
    });
    assert_eq!(calls, [2, 2]);
    assert_eq!(
        result,
        Err(PanelSearchError::Exhausted {
            label: "changed",
            lower: 2,
            upper: 2,
            step: 1,
            last_checked: 2,
        })
    );
}

#[test]
fn search_supports_the_full_unsigned_range() {
    let max = u64::MAX;
    assert_eq!(
        first_feasible_panel(1, max, 1, "last", |n| n == max),
        Ok(max)
    );
    assert_eq!(
        first_feasible_panel(max - 1, max, max, "wide", |_| true),
        Ok(max)
    );
    assert_eq!(
        first_feasible_panel(max, max, 2, "empty", |_| true),
        Err(PanelSearchError::EmptyGrid)
    );
}

#[test]
fn spline_is_even_and_has_compact_support() {
    for (u, expected) in [
        (0.0, 2.0 / 3.0),
        (0.5, 23.0 / 48.0),
        (1.0, 1.0 / 6.0),
        (1.5, 1.0 / 48.0),
    ] {
        let value = cubic_bspline_centered(u);
        assert!((value - expected).abs() <= f64::EPSILON);
        assert_eq!(value, cubic_bspline_centered(-u));
    }
    for u in [-f64::INFINITY, -2.1, -2.0, 2.0, 2.1, f64::INFINITY] {
        assert_eq!(cubic_bspline_centered(u), 0.0);
    }
    assert!(cubic_bspline_centered(f64::NAN).is_nan());
}
