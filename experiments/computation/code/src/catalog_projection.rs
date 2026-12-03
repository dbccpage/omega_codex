#[test]
fn edge_reports_and_histories() {
    for labels in 2..=5 {
        let mut local = 0;
        let mut compatible = 0;
        let mut folded = 0;
        let mut faithful = 0;
        for u in 0..labels {
            for v in 0..labels {
                for w in 0..labels {
                    for z in 0..labels {
                        if u == v || w == z {
                            continue;
                        }
                        local += 1;
                        let mut realizations = 0;
                        for middle in 0..labels {
                            let actual = [(u, middle), (middle, z)];
                            if actual == [(u, v), (w, z)] {
                                realizations += 1;
                            }
                        }
                        assert_eq!(realizations, usize::from(v == w));
                        if realizations == 1 {
                            compatible += 1;
                            let through = [u, v, z];
                            let back = [u, v, u];
                            if through == back {
                                folded += 1;
                            } else {
                                faithful += 1;
                            }
                        }
                    }
                }
            }
        }
        let edge = labels * (labels - 1);
        assert_eq!((local, compatible), (edge * edge, edge * (labels - 1)));
        assert_eq!((faithful, folded), (edge * (labels - 2), edge));
    }
}

#[test]
fn repair_gain_and_arrivals() {
    // Run the original clamped recurrence, including a subcritical control.
    for start in 0_i64..=5 {
        for arrivals in 0..=3 {
            for gain in 1..=4 {
                for repairs in 0..=3 {
                    let mut q = start;
                    for t in 1..=12 {
                        q = (q + arrivals + gain * repairs - repairs).max(0);
                        assert_eq!(q, start + t * (arrivals + (gain - 1) * repairs));
                        assert_eq!(q == start, arrivals == 0 && (gain == 1 || repairs == 0));
                    }
                }
            }
        }
    }
    let mut q = 5_i64;
    for _ in 0..10 {
        q = (q + 1 - 3).max(0);
    }
    assert_eq!(q, 0);
}
