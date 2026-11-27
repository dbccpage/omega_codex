//! Checks for DER-11010 (`WitnessedDifference.SequentialRetention`, Rust module
//! `omega_codex_kernels::spine::information::sequential_retention`).
//!
//! What is compared with what:
//! - `adequate` against `proper` (Lean `adequate_iff_proper`) for every summary into at most
//!   three values, on generated carriers and on the three fixtures;
//! - `jointly_determined` against the absence of a self-conflict (Lean
//!   `jointlyDetermined_iff_no_loop`), and against the existence of an adequate summary;
//! - the least adequate summary size, found by search over every summary, against the
//!   chromatic number of the conflict graph, found by search over every colouring;
//! - the lookup decoder against the query on every listed state (Lean `lookup_decodes`);
//! - the fixture values of the Lean module: parity 2, repeated report 1, pentagon 3, with the
//!   query alone taking 5 values on the pentagon.
//!
//! Finite checks are evidence for the cases run. The statement for every carrier is the Lean
//! module. That the least count is a chromatic number is the definition of that number; the
//! count against every later report at once is OWE-9010.

use omega_codex_kernels::spine::information::sequential_retention::{
    adequate, chromatic_number, conflict, has_loop, jointly_determined, least_summary, lookup,
    parity_fixture, pentagon_fixture, proper, record_values, repeat_fixture, table_summary, State,
};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u32 {
        (self.next() % n) as u32
    }
}

fn generated(rng: &mut Rng) -> Vec<State> {
    let n = 1 + rng.below(7) as usize;
    (0..n)
        .map(|_| State { record: rng.below(4), later: rng.below(3), query: rng.below(3) })
        .collect()
}

fn summaries(vals: &[u32], c: u32) -> Vec<Vec<u32>> {
    let mut out: Vec<Vec<u32>> = vec![Vec::new()];
    for _ in vals {
        let mut next = Vec::new();
        for t in &out {
            for v in 0..c {
                let mut u = t.clone();
                u.push(v);
                next.push(u);
            }
        }
        out = next;
    }
    out
}

#[test]
fn adequate_is_proper_on_generated_carriers() {
    let mut rng = Rng(11010);
    let mut cases = 0u32;
    let mut adequate_cases = 0u32;
    for _ in 0..600 {
        let xs = generated(&mut rng);
        let vals = record_values(&xs);
        for t in summaries(&vals, 3) {
            let tau = |b: u32| table_summary(&vals, &t, b);
            let a = adequate(&xs, &tau);
            assert_eq!(a, proper(&xs, &tau), "carrier {xs:?}, summary {t:?}");
            cases += 1;
            adequate_cases += a as u32;
        }
    }
    assert!(cases > 10_000, "only {cases} cases");
    assert!(adequate_cases > 1_000 && adequate_cases < cases, "both outcomes must occur");
}

#[test]
fn joint_determination_is_no_self_conflict_and_is_needed() {
    let mut rng = Rng(3802);
    let (mut determined, mut not_determined) = (0u32, 0u32);
    for _ in 0..3000 {
        let xs = generated(&mut rng);
        let jd = jointly_determined(&xs);
        assert_eq!(jd, !has_loop(&xs), "carrier {xs:?}");
        // keeping the whole record is adequate exactly when the query is jointly determined
        assert_eq!(jd, adequate(&xs, &|b| b), "carrier {xs:?}");
        // and no summary at all is adequate otherwise
        assert_eq!(jd, least_summary(&xs).is_some(), "carrier {xs:?}");
        if jd {
            determined += 1;
        } else {
            not_determined += 1;
        }
    }
    assert!(determined > 200 && not_determined > 200, "{determined} / {not_determined}");
}

#[test]
fn least_summary_is_the_chromatic_number() {
    let mut rng = Rng(2026);
    let mut histogram = [0u32; 5];
    for _ in 0..3000 {
        let xs = generated(&mut rng);
        let least = least_summary(&xs);
        assert_eq!(least, chromatic_number(&xs), "carrier {xs:?}");
        if let Some(c) = least {
            histogram[c as usize] += 1;
        }
    }
    // the generated carriers must exercise more than one value
    assert!(histogram[1] > 0 && histogram[2] > 0 && histogram[3] > 0, "{histogram:?}");
}

#[test]
fn lookup_decodes_under_an_adequate_summary() {
    let mut rng = Rng(77);
    let mut checked = 0u32;
    for _ in 0..1500 {
        let xs = generated(&mut rng);
        let vals = record_values(&xs);
        for t in summaries(&vals, 2) {
            let tau = |b: u32| table_summary(&vals, &t, b);
            if adequate(&xs, &tau) {
                for x in &xs {
                    assert_eq!(lookup(&xs, &tau, tau(x.record), x.later), Some(x.query));
                    checked += 1;
                }
            } else {
                // some listed state is decoded wrongly by the lookup table
                assert!(xs.iter().any(|x| lookup(&xs, &tau, tau(x.record), x.later) != Some(x.query)));
            }
        }
    }
    assert!(checked > 1_000);
}

#[test]
fn parity_needs_the_bit() {
    let xs = parity_fixture();
    assert!(jointly_determined(&xs));
    assert!(adequate(&xs, &|b| b));
    assert!(!adequate(&xs, &|_| 0));
    assert!(conflict(&xs, 0, 1) && !conflict(&xs, 0, 0));
    assert_eq!(least_summary(&xs), Some(2));
    assert_eq!(chromatic_number(&xs), Some(2));
    // with no later report the query is not determined by the record at all
    let alone: Vec<State> = xs.iter().map(|x| State { later: 0, ..*x }).collect();
    assert!(!jointly_determined(&alone));
    assert_eq!(least_summary(&alone), None);
}

#[test]
fn a_repeated_report_needs_nothing_kept() {
    let xs = repeat_fixture();
    assert!(adequate(&xs, &|_| 0));
    assert_eq!(least_summary(&xs), Some(1));
    assert_eq!(chromatic_number(&xs), Some(1));
    // the query alone takes three values
    let mut q: Vec<u32> = xs.iter().map(|x| x.query).collect();
    q.dedup();
    assert_eq!(q.len(), 3);
}

#[test]
fn the_pentagon_needs_three() {
    let xs = pentagon_fixture();
    let vals = record_values(&xs);
    assert_eq!(vals.len(), 5);
    // the conflict graph is the 5-cycle
    for b in 0..5u32 {
        for c in 0..5u32 {
            let adjacent = (b + 1) % 5 == c || (c + 1) % 5 == b;
            assert_eq!(conflict(&xs, b, c), adjacent, "{b} {c}");
        }
    }
    // no two-valued summary is adequate: all 32 are tried
    let two = summaries(&vals, 2);
    assert_eq!(two.len(), 32);
    assert!(two.iter().all(|t| !adequate(&xs, &|b| table_summary(&vals, t, b))));
    // the Lean summary 0, 1, 0, 1, 2 is adequate
    let colour = [0u32, 1, 0, 1, 2];
    assert!(adequate(&xs, &|b| colour[b as usize]));
    assert_eq!(least_summary(&xs), Some(3));
    assert_eq!(chromatic_number(&xs), Some(3));
    // read alone, the record must be kept whole: five values
    let alone: Vec<State> = xs.iter().map(|x| State { later: 0, ..*x }).collect();
    assert_eq!(least_summary(&alone), Some(5));
}
