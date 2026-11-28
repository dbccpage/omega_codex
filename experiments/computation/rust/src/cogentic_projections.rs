fn character(x: u32) -> i32 {
    match x % 5 {
        0 => 0,
        r if (0..5).any(|a| a*a % 5 == r) => 1,
        _ => -1,
    }
}

#[test]
fn base_roots_do_not_fix_the_character_sum() {
    let xs = [0, 1, 2, 3, 4];
    let cubic = xs.map(|x| x * (x*x + 2) % 5);
    assert_eq!(xs.map(|x| x == 0), cubic.map(|y| y == 0));
    assert_eq!(xs.map(character).iter().sum::<i32>(), 0);
    assert_eq!(cubic.map(character), [0, -1, -1, -1, -1]);
    assert_eq!(13_u32.pow(4) % 85, 1);
    assert_eq!(85 % 17, 0);
    assert_ne!(4 % 16, 0);
}

#[test]
fn split_products_satisfy_the_squared_bound() {
    let mut counts = [0; 2];
    for a in 0..=16 {
        for b in 0..=16-a {
            for c in 0..=16-a-b {
                for d in 0..=16-a-b-c {
                    let powers = [a,b,c,d,16-a-b-c-d];
                    if powers.iter().all(|e| e % 2 == 0) {
                        counts[0] += 1;
                        continue;
                    }
                    counts[1] += 1;
                    let roots = powers.iter().filter(|&&e| e > 0).count() as i32;
                    let mut sum = 0;
                    for x in 0..5 {
                        let mut value = 1;
                        for (root, &power) in powers.iter().enumerate() {
                            for _ in 0..power {
                                value = value * (x + 5 - root as u32) % 5;
                            }
                        }
                        sum += character(value);
                    }
                    assert!(sum*sum <= 5*(roots-1).pow(2), "{powers:?}");
                }
            }
        }
    }
    assert_eq!(counts, [495, 4350]);
}

fn round_first(p: u32, q: u32, grid: u32) -> u32 {
    let floor = grid*p / q;
    let r = grid*p % q;
    floor + u32::from(2*r >= q)
}

#[test]
fn two_action_rounding_is_nearest_with_a_sharp_radius() {
    for grid in 1..=24 {
        for q in 1..=48 {
            for p in 0..=q {
                let picked = round_first(p, q, grid);
                let distance = |k: u32| (k*q).abs_diff(grid*p);
                let best = (0..=grid).min_by_key(|&k| (distance(k), grid-k)).unwrap();
                assert_eq!(picked, best);
                assert!(2*distance(picked) <= q);
            }
        }
        assert_eq!(round_first(1, 2*grid, grid), 1);
        if grid % 2 == 1 {
            let first = round_first(1, 2, grid);
            assert_ne!(first, grid-first);
        }
    }
    assert_eq!(round_first(3, 4, 1), round_first(4, 5, 1));
    let within_fifth = |p: u32, q: u32| 5*(q-p) <= q;
    assert!(!within_fifth(3, 4));
    assert!(within_fifth(4, 5));
}
