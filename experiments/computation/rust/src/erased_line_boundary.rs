// AG(2,3) with point index 3*x+y. The test uses no stored list of lines.
fn affine_lines() -> Vec<u16> {
    let mut lines = Vec::new();
    for a in 0_i32..9 {
        for b in a + 1..9 {
            for c in b + 1..9 {
                let dx = |i: i32| i / 3 - a / 3;
                let dy = |i: i32| i % 3 - a % 3;
                if (dx(b) * dy(c) - dy(b) * dx(c)).rem_euclid(3) == 0 {
                    lines.push((1 << a) | (1 << b) | (1 << c));
                }
            }
        }
    }
    lines
}

#[test]
fn two_removed_lines_determine_equality_or_inequality_with_multiplicity() {
    let lines = affine_lines();
    assert_eq!(lines.len(), 12);
    let mut violations = Vec::new();
    for assignment in 0_u16..512 {
        let mut bad_lines = 0_u16;
        for (i, line) in lines.iter().enumerate() {
            let ones = assignment & line;
            if ones == 0 || ones == *line {
                bad_lines |= 1 << i;
            }
        }
        // Each single deletion still leaves a violated line.
        assert!(bad_lines.count_ones() >= 2);
        violations.push(bad_lines);
    }

    let mut intersecting = 0;
    let mut parallel = 0;
    for (i, first) in lines.iter().enumerate() {
        for (j, second) in lines.iter().enumerate().skip(i + 1) {
            let deleted = (1 << i) | (1 << j);
            let mut counts = [[0_u16; 2]; 2];
            for (assignment, bad_lines) in violations.iter().enumerate() {
                if bad_lines & !deleted != 0 {
                    continue;
                }
                let assignment = assignment as u16;
                // Read whole line colors, requiring the monochrome premise.
                let color = |line: u16| {
                    let ones = assignment & line;
                    assert!(ones == 0 || ones == line);
                    usize::from(ones != 0)
                };
                counts[color(*first)][color(*second)] += 1;
            }
            if first & second == 0 {
                assert_eq!(counts, [[0, 6], [6, 0]]);
                parallel += 1;
            } else {
                assert_eq!(counts, [[1, 0], [0, 1]]);
                intersecting += 1;
            }
        }
    }
    assert_eq!((intersecting, parallel), (54, 12));
}
