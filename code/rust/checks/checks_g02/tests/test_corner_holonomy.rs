use checks_g02::corner_holonomy::{act, corner_holonomy, is_turn, mul, order, transpose, ONE, QX, QY, QZ};

#[test]
fn corner_turns_the_frame_a_quarter_turn_about_the_face_normal() {
    let h = corner_holonomy().unwrap();
    assert!(is_turn(&h));
    assert_eq!(act(&h, [1, 0, 0]), Some([1, 0, 0]));
    assert_eq!(act(&h, [0, 1, 0]), Some([0, 0, 1]));
    assert_eq!(act(&h, [0, 0, 1]), Some([0, -1, 0]));
    assert_eq!(order(&h, 8), Some(4));
}

#[test]
fn fold_without_corner_gives_identity() {
    assert_eq!(mul(&transpose(&QZ), &QZ), Some(ONE));
}

#[test]
fn two_corners_of_one_face_commute() {
    let h = corner_holonomy().unwrap();
    let h2 = mul(&QY, &mul(&transpose(&QX), &transpose(&QZ)).unwrap()).unwrap();
    assert!(is_turn(&h2));
    assert_eq!(act(&h2, [1, 0, 0]), Some([1, 0, 0]));
    assert_eq!(mul(&h, &h2), mul(&h2, &h));
}

#[test]
fn hinges_along_different_lines_do_not_commute() {
    assert_ne!(mul(&QZ, &QX), mul(&QX, &QZ));
    let p = mul(&QX, &QZ).unwrap();
    for v in [[1, 0, 0], [0, 1, 0], [0, 0, 1]] {
        assert_ne!(act(&p, v), Some(v));
    }
    assert_eq!(order(&p, 8), Some(3));
}

#[test]
fn turn_deficits_sum_to_four_chi() {
    let chi = |v: i64, e: i64, f: i64| v - e + f;
    assert_eq!(8 * (4 - 3), 4 * chi(8, 12, 6));
    assert_eq!(8 * (4 - 3) + 12 * (4 - 4) + 6 * (4 - 4), 4 * chi(26, 48, 24));
}
