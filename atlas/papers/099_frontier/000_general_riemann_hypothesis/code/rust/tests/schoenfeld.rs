use rh_kernels::schoenfeld::{verify, RELEASE_DATA};

const FIRST: &str = "(78, 8749, 396, 108, 109)";

fn edit(from: &str, to: &str) -> String {
    assert_eq!(RELEASE_DATA.matches(from).count(), 1);
    RELEASE_DATA.replacen(from, to, 1)
}

#[test]
fn verifies_all_intervals_with_exact_arithmetic() {
    assert_eq!(verify(RELEASE_DATA).unwrap(), 139);
    // A slightly weaker square-root witness still discharges both strict margins.
    assert_eq!(
        verify(&edit(FIRST, "(78, 8748, 396, 108, 109)")).unwrap(),
        139
    );
}

#[test]
fn rejects_false_bounds_at_the_interval_where_they_occur() {
    for (row, reason) in [
        ("(72, 8749, 396, 108, 109)", "endpoint outside"),
        ("(78, 8750, 396, 108, 109)", "square-root lower bound"),
        ("(78, 8749, 397, 108, 109)", "logarithm lower bound"),
        ("(78, 8749, 396, 109, 109)", "LCM lower bound"),
        ("(78, 8749, 396, 108, 108)", "LCM upper bound"),
        ("(78, 8749, 396, 108, 250)", "strict upper margin"),
        ("(78, 8749, 396, 0, 109)", "strict lower margin"),
    ] {
        let diagnostic = verify(&edit(FIRST, row)).unwrap_err();
        assert!(diagnostic.contains(reason), "{row}: {diagnostic}");
    }
}

#[test]
fn rejects_a_gap_and_an_incomplete_or_ambiguous_data_declaration() {
    let altered = [
        edit("  (78, 8749, 396, 108, 109),\n", ""),
        edit(
            FIRST,
            "(78, 8749, 396, 108, 109), (78, 8749, 396, 108, 109)",
        ),
        edit("30000, 175397", "29999, 175397"),
        edit("dataEnd : Nat := 30001", "dataEnd : Nat := 29999"),
        edit(FIRST, "(78, 8749, 396, 108, 109, 0)"),
        edit(FIRST, "(78, 8749, 396, 108, 108 + 1)"),
    ];
    for data in altered {
        assert!(verify(&data).is_err());
    }
}
