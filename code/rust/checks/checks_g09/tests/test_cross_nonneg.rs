//! test_cross_nonneg: direct integer checks of DER-216's cross_nonneg statement.

fn cross_gap(x: i64, y: i64, s: i64, t: i64, d: i64) -> i64 {
    let diagonal_product = (x * x + s) * (y * y + t);
    let off_diagonal = x * y + d;
    diagonal_product - off_diagonal * off_diagonal
}

#[test]
fn cross_nonneg_on_admitted_integer_grid() {
    let mut admitted = 0;
    let mut determinant_boundary = 0;
    let mut zero_t = 0;
    for s in 0..=4 {
        for t in 0..=4 {
            for d in -4..=4 {
                let determinant = s * t - d * d;
                if determinant < 0 {
                    continue;
                }
                for x in -4..=4 {
                    for y in -4..=4 {
                        assert!(
                            cross_gap(x, y, s, t, d) >= 0,
                            "negative gap at x={x}, y={y}, s={s}, t={t}, d={d}"
                        );
                        admitted += 1;
                        determinant_boundary += usize::from(determinant == 0);
                        zero_t += usize::from(t == 0);
                    }
                }
            }
        }
    }
    assert_eq!(admitted, 7_209);
    assert_eq!(determinant_boundary, 1_701);
    assert_eq!(zero_t, 405);
}

#[test]
fn cross_nonneg_needs_the_determinant_premise() {
    // s = t = 0 and d = 1 violate d² ≤ st while preserving s,t ≥ 0.
    assert_eq!(cross_gap(0, 0, 0, 0, 1), -1);
}
