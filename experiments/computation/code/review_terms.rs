#[test]
fn bounded_observers_can_agree_before_a_distinguishing_action() {
    let next = [None, Some(0usize), Some(1usize)];
    let observe = |steps: usize, start| {
        (0..steps).try_fold(start, |at: usize, _| next[at]).is_some()
    };
    for steps in 0..=1 {
        assert_eq!(observe(steps, 1), observe(steps, 2));
    }
    assert!(!observe(2, 1));
    assert!(observe(2, 2));
}

#[test]
fn projection_of_a_path_can_pass_through_a_new_vertex() {
    let image = [0, 1];
    let edges = [(0, 2), (2, 1)];
    assert!(edges.iter().all(|(u, v)| !(image.contains(u) && image.contains(v))));
    let mut reached = vec![image[0]];
    let mut i = 0;
    while i < reached.len() {
        for &(u, v) in &edges {
            if u == reached[i] && !reached.contains(&v) {
                reached.push(v);
            }
        }
        i += 1;
    }
    assert!(reached.contains(&image[1]));
}

#[test]
fn real_block_loses_the_sign_needed_after_a_quarter_turn() {
    let realify = |(a, b): (i32, i32)| [[a, -b], [b, a]];
    let rotate = |m: [[i32; 2]; 2]| [[-m[1][0], -m[1][1]], m[0]];
    let plus = realify((0, 1));
    let minus = realify((0, -1));
    assert_eq!(plus[0][0], minus[0][0]);
    assert_eq!((rotate(plus)[0][0], rotate(minus)[0][0]), (-1, 1));
    for a in -3..=3 {
        for b in -3..=3 {
            let matrix = realify((a, b));
            assert_eq!((matrix[0][0], matrix[1][0]), (a, b));
        }
    }
}
