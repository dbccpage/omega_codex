use mark_witness_checks::{all_four, bridges, loop_only, pair, poles, self_loop, sym};

const POINTS: [u8; 2] = [0, 1];

#[test]
fn oriented_pair_is_irreflexive_and_has_one_instance() {
    let mut instances = Vec::new();
    for x in POINTS {
        for y in POINTS {
            if pair(x, y) {
                instances.push((x, y));
            }
            if x == y {
                assert!(!pair(x, y), "a diagonal pair is related");
            }
        }
    }
    assert_eq!(instances, vec![(0, 1)]);
}

#[test]
fn identifying_endpoints_makes_a_loop() {
    let collapse = |_x: u8| 0u8;
    let mut image_loops = 0u8;
    for x in POINTS {
        for y in POINTS {
            if pair(x, y) && collapse(x) == collapse(y) {
                image_loops += 1;
                assert_eq!((collapse(x), collapse(y)), (0, 0));
            }
        }
    }
    assert_eq!(image_loops, 1);
}

#[test]
fn forgetting_order_is_not_one_blob() {
    let mut related = Vec::new();
    for x in POINTS {
        for y in POINTS {
            if sym(x, y) {
                related.push((x, y));
            }
            if x == y {
                assert!(!sym(x, y), "symmetric closure gained a loop");
            }
        }
    }
    assert_eq!(related, vec![(0, 1), (1, 0)]);
    assert_ne!(POINTS[0], POINTS[1]);
}

#[test]
fn reciprocity_permits_a_loop() {
    for x in POINTS {
        for y in POINTS {
            if self_loop(x, y) {
                assert!(self_loop(y, x), "the loop is not its own reverse");
            }
        }
    }
    assert!(self_loop(0, 0));
    assert!(!self_loop(0, 1));
    assert!(!self_loop(1, 0));
    assert!(!self_loop(1, 1));
}

#[test]
fn irreflexive_related_points_differ() {
    for x in POINTS {
        for y in POINTS {
            if pair(x, y) {
                assert_ne!(x, y);
            }
            if sym(x, y) {
                assert_ne!(x, y);
            }
        }
    }
    assert_ne!(1, 0);
    assert!(!pair(1, 0), "inequality alone was treated as the oriented instance");
}

#[test]
fn exclusion_does_not_yield_irreflexivity() {
    assert!(!loop_only(0, 1), "an off-diagonal pair was not excluded");
    assert!(loop_only(0, 0), "the loop was lost");
    let mut excluded = 0u8;
    for x in POINTS {
        for y in POINTS {
            if !loop_only(x, y) {
                excluded += 1;
            }
        }
    }
    assert_eq!(excluded, 3);
}

#[test]
fn two_roles_share_one_occupant() {
    let payer = 0u8;
    let payee = 1u8;
    assert_ne!(payer, payee);
    let occupant = |_role: u8| 0u8;
    assert_eq!(occupant(payer), occupant(payee));
}

#[test]
fn four_poles_do_not_collapse_to_two_occupants() {
    let found = poles();
    assert_eq!(found.len(), 4);
    for i in 0..found.len() {
        for j in (i + 1)..found.len() {
            assert_ne!(found[i], found[j], "two poles share a filler");
        }
    }
    for incidence in POINTS {
        let left = (incidence, 0u8);
        let right = (incidence, 1u8);
        assert_ne!(left, right);
    }
    for a in found {
        for b in found {
            if a.0 != b.0 {
                assert_ne!(a, b);
            }
        }
    }
}

fn satisfies_deletion(drop: u8) -> bool {
    let bits = [false, true];
    for &p1 in &bits {
        for &p2 in &bits {
            for &p3 in &bits {
                for &p4 in &bits {
                    for &c in &bits {
                        for &d in &bits {
                            if !bridges(p1, p2, p3, p4, c, d) {
                                continue;
                            }
                            let kept = match drop {
                                1 => !p1 && p2 && p3 && p4,
                                2 => p1 && !p2 && p3 && p4,
                                3 => p1 && p2 && !p3 && p4,
                                4 => p1 && p2 && p3 && !p4,
                                _ => false,
                            };
                            if kept {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

#[test]
fn conditional_bridges_have_no_full_model_and_each_deletion_does() {
    let bits = [false, true];
    let mut full = 0u32;
    let mut surveyed = 0u32;
    for &p1 in &bits {
        for &p2 in &bits {
            for &p3 in &bits {
                for &p4 in &bits {
                    for &c in &bits {
                        for &d in &bits {
                            surveyed += 1;
                            if bridges(p1, p2, p3, p4, c, d) && all_four(p1, p2, p3, p4) {
                                full += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(surveyed, 64);
    assert_eq!(full, 0);
    assert!(satisfies_deletion(1));
    assert!(satisfies_deletion(2));
    assert!(satisfies_deletion(3));
    assert!(satisfies_deletion(4));
}

#[test]
fn reciprocal_loop_does_not_decide_the_two_sides() {
    let loop_ok = |a: bool, b: bool| (!a || b) && (!b || a);
    assert!(loop_ok(false, false));
    assert!(!(false && false));
    assert!(loop_ok(true, true));
    let equivalent_sides = (true, true);
    assert_eq!(equivalent_sides.0, equivalent_sides.1);
    assert!(loop_ok(equivalent_sides.0, equivalent_sides.1));
    assert!(!loop_ok(true, false));
    assert!(!loop_ok(false, true));
}
