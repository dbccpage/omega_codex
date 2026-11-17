//! Checks `normal_forms::ir::PyRandom` against CPython 3.13 `random.Random` draws.

use normal_forms::ir::PyRandom;

#[test]
fn seeded_draws_match_cpython() {
    // (seed, getrandbits(32) x3, randint(10, 99) x5, choice, sample of 5 take 2,
    //  sample(range(100), 3), getrandbits(40)), printed by CPython 3.13.
    type Case = (i128, [u64; 3], [i64; 5], &'static str, [&'static str; 2], [i64; 3], u64);
    let cases: [Case; 6] = [
        (0, [3626764237, 1654615998, 3255389356], [63, 15, 43, 75, 72], "b", ["z", "w"], [45, 74, 27], 152491468918),
        (1, [577090037, 2444712010, 3639700191], [18, 42, 25, 73, 67], "b", ["w", "y"], [12, 62, 3], 918664801510),
        (42, [2746317213, 478163327, 107420369], [45, 41, 38, 27, 23], "c", ["v", "x"], [75, 54, 4], 98912225902),
        (
            20261101,
            [3162539035, 390951650, 497262884],
            [60, 17, 98, 15, 16],
            "c",
            ["y", "z"],
            [42, 16, 18],
            1058479296913,
        ),
        (
            (1i128 << 40) + 7,
            [2635837658, 3209733218, 3500038837],
            [91, 83, 70, 42, 88],
            "a",
            ["v", "w"],
            [66, 92, 46],
            487019997921,
        ),
        (-5, [2675342405, 1097127993, 3185950873], [55, 98, 93, 77, 13], "b", ["y", "x"], [20, 14, 47], 955497375906),
    ];
    for (seed, bits, ints, choice, sample, sample_range, bits40) in cases {
        let mut r = PyRandom::new(seed);
        let got_bits: Vec<u64> = (0..3).map(|_| r.getrandbits(32)).collect();
        assert_eq!(got_bits, bits, "seed {seed}");
        let got_ints: Vec<i64> = (0..5).map(|_| r.randint(10, 99)).collect();
        assert_eq!(got_ints, ints, "seed {seed}");
        assert_eq!(*r.choice(&["a", "b", "c"]), choice, "seed {seed}");
        assert_eq!(r.sample(&["x", "y", "z", "w", "v"], 2), sample, "seed {seed}");
        let range: Vec<i64> = (0..100).collect();
        assert_eq!(r.sample(&range, 3), sample_range, "seed {seed}");
        assert_eq!(r.getrandbits(40), bits40, "seed {seed}");
    }
}

#[test]
fn randint_stays_in_range_and_covers_it() {
    let mut r = PyRandom::new(7);
    let mut seen = [false; 6];
    for _ in 0..600 {
        let v = r.randint(3, 8);
        assert!((3..=8).contains(&v));
        seen[(v - 3) as usize] = true;
    }
    assert!(seen.iter().all(|s| *s));
}
