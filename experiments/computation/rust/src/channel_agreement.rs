use std::collections::VecDeque;

type Channel = Option<[bool; 2]>;
const ROLES: usize = 4;
const EDGES: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
const CHANNELS: [Channel; 5] = [
    None,
    Some([false, false]),
    Some([true, true]),
    Some([false, true]),
    Some([true, false]),
];

fn bit(labels: usize, role: usize) -> usize {
    (labels >> role) & 1
}

fn compatible(channels: &[Channel; 6], labels: usize) -> bool {
    EDGES.iter().zip(channels).all(|(&(u, v), channel)| {
        channel.is_none_or(|code| code[bit(labels, u)] == code[bit(labels, v)])
    })
}

fn components(channels: &[Channel; 6]) -> [usize; ROLES] {
    let mut neighbors = [0usize; ROLES];
    for (&(u, v), channel) in EDGES.iter().zip(channels) {
        if channel.is_some_and(|code| code[0] != code[1]) {
            neighbors[u] |= 1 << v;
            neighbors[v] |= 1 << u;
        }
    }
    let mut component = [ROLES; ROLES];
    for root in 0..ROLES {
        if component[root] != ROLES {
            continue;
        }
        component[root] = root;
        let mut queue = VecDeque::from([root]);
        while let Some(u) = queue.pop_front() {
            for (v, value) in component.iter_mut().enumerate() {
                if neighbors[u] & (1 << v) != 0 && *value == ROLES {
                    *value = root;
                    queue.push_back(v);
                }
            }
        }
    }
    component
}

#[test]
fn four_role_reports_force_exactly_the_component_equalities() {
    let mut connected = 0;
    for mut word in 0..CHANNELS.len().pow(EDGES.len() as u32) {
        let channels = std::array::from_fn(|_| {
            let code = CHANNELS[word % CHANNELS.len()];
            word /= CHANNELS.len();
            code
        });
        let component = components(&channels);
        let solutions: Vec<_> = (0..1 << ROLES)
            .filter(|&x| compatible(&channels, x))
            .collect();
        let count = (0..ROLES).filter(|&u| component[u] == u).count();
        assert_eq!(solutions.len(), 1 << count);
        for (u, v) in EDGES {
            let forced = solutions.iter().all(|&x| bit(x, u) == bit(x, v));
            assert_eq!(forced, component[u] == component[v], "{channels:?} {u} {v}");
        }
        connected += usize::from(count == 1);
    }
    assert_eq!(connected, 6256);
}

#[test]
fn relay_pins_expose_a_failed_comparison_even_in_characteristic_two() {
    for code in CHANNELS.iter().flatten() {
        let mut counts = [[0u8; 2]; 2];
        for (x, row) in counts.iter_mut().enumerate() {
            for (y, count) in row.iter_mut().enumerate() {
                for u in 0..2 {
                    for v in 0..2 {
                        if x == u && code[u] == code[v] && v == y {
                            *count += 1;
                        }
                    }
                }
                assert_eq!(*count, u8::from(code[x] == code[y]));
            }
        }
        assert_eq!(counts.iter().flatten().sum::<u8>() % 2, 0);
        assert_eq!(counts[0][1], u8::from(code[0] == code[1]));
    }
}

#[test]
fn two_lossy_parallel_channels_can_recover_a_two_bit_label() {
    let labels = 0u8..4;
    for shift in [0, 1] {
        assert!(labels.clone().any(|x| labels
            .clone()
            .any(|y| x != y && ((x ^ y) >> shift) & 1 == 0)));
    }
    for x in labels.clone() {
        for y in labels.clone() {
            assert_eq!((x & 1, x >> 1) == (y & 1, y >> 1), x == y);
        }
    }
}
