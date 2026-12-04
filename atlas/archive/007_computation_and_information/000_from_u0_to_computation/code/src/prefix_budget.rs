// Independently enumerate subsets of all words through depth three.
// Heap indices put the children of a word at 2p and 2p+1; the root is 1.
fn depth(word: u32) -> u32 {
    word.ilog2()
}

fn prefix_of(prefix: u32, word: u32) -> bool {
    depth(prefix) <= depth(word) && word >> (depth(word) - depth(prefix)) == prefix
}

#[test]
fn exhaustive_short_program_cap() {
    let mut codes = 0;
    let mut full_mass = 0;
    let mut maxima = [0usize; 4];
    for mask in 0u32..(1 << 15) {
        let words: Vec<u32> = (1..=15).filter(|w| mask & (1 << (w - 1)) != 0).collect();
        if words.iter().any(|a| words.iter().any(|b| a != b && prefix_of(*a, *b))) {
            continue;
        }
        codes += 1;
        let mass: u32 = words.iter().map(|w| 1 << (3 - depth(*w))).sum();
        assert!(mass <= 8);
        full_mass += usize::from(mass == 8);
        for (level, maximum) in maxima.iter_mut().enumerate() {
            let count = words.iter().filter(|w| depth(**w) <= level as u32).count();
            *maximum = (*maximum).max(count);
        }
    }
    assert_eq!((codes, full_mass), (677, 26));
    assert_eq!(maxima, [1, 2, 4, 8]);
}

#[test]
fn reachable_output_changes_without_changing_short_count() {
    let unreachable = |word: &str| (word == "0").then_some("0000");
    let covered = |word: &str| match word {
        "0" => Some("0000"),
        "11111" => Some("1111"),
        _ => None,
    };
    for p in ["", "0", "1", "00", "01", "10", "11"] {
        assert_eq!(unreachable(p), covered(p));
    }
    assert_eq!(unreachable("11111"), None);
    assert_eq!(covered("11111"), Some("1111"));
}

// Columns of A shift the initial state along a three-state chain and then to zero.
// Integer coordinates here are exact. The observation is its last coordinate.
#[test]
fn a_full_state_relation_detects_a_forged_early_cutoff() {
    fn step([a, b, _]: [i32; 3]) -> [i32; 3] {
        [0, a, b]
    }

    let z = [1, 0, 0];
    let az = step(z);
    let a2z = step(az);
    assert_eq!([z[2], az[2], a2z[2]], [0, 0, 1]);
    // A proposed annihilator s² would predict zero for every later report.
    assert_ne!(a2z, [0, 0, 0]);
    assert_eq!(step(a2z), [0, 0, 0]);
    // Contrast a silent invariant subspace for the same observation.
    let silent_step = |[a, _, _]: [i32; 3]| [0, a, 0];
    assert_eq!([z[2], silent_step(z)[2]], [0, 0]);
    assert_eq!(silent_step(silent_step(z)), [0, 0, 0]);
}
