//! From the repository root, regenerate the fixture with:
//! `lake build MUB.CubeFibers`, then
//! `lake env lean --run fm/lean/MUB/Tests/CubeFibersOracle.lean > code/rust/math/mub/cube_fibers_lean.tsv`.

use omega_mub_math::arithmetic::enumeration::weak_compositions;
use omega_mub_math::arithmetic::{cyclotomic::Cyc12, rational::ri};
use omega_mub_math::cube_fibers::verify_sixth_root_cube_fibers;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

const FIXTURE: &str = include_str!("../tests/fixtures/cube_fibers_lean.tsv");
const CONTROL: &str = "3 0 0 3 0 0";
const SURVIVORS: [[usize; 6]; 3] = [[0, 2, 0, 2, 0, 2], [1; 6], [2, 0, 2, 0, 2, 0]];

// Lean's pair (a, b) means a + b*z, where z = zeta12^2.
fn from_lean(a: i64, b: i64) -> Cyc12 {
    Cyc12 {
        a: [ri(a), ri(0), ri(b), ri(0)],
    }
}

fn check_oracle(table: &str) -> Result<(), String> {
    let mut rows = BTreeMap::new();
    for line in table.lines() {
        let (key, moments) = line
            .split_once('\t')
            .ok_or_else(|| format!("missing moments: {line}"))?;
        let coordinates: Vec<i64> = moments
            .split_ascii_whitespace()
            .map(str::parse)
            .collect::<Result<_, _>>()
            .map_err(|_| format!("invalid moments for {key}"))?;
        let [a, b, c, d] = coordinates[..] else {
            return Err(format!("expected four coordinates for {key}"));
        };
        if rows.insert(key, [a, b, c, d]).is_some() {
            return Err(format!("duplicate histogram {key}"));
        }
    }

    let census = verify_sixth_root_cube_fibers()?;
    assert_eq!(census.histograms_checked, 462);
    let compositions = weak_compositions(6, 6, 462).expect("six entries in six bins");
    assert_eq!(compositions.len(), census.histograms_checked);
    let roots: [Cyc12; 6] = std::array::from_fn(|k| Cyc12::zeta12(2 * k as i32));
    let mut lean_survivors = Vec::new();
    for composition in compositions {
        let counts: [usize; 6] = composition.try_into().expect("six bins");
        let key = counts.map(|n| n.to_string()).join(" ");
        let [a, b, c, d] = rows
            .remove(key.as_str())
            .ok_or_else(|| format!("missing histogram {key}"))?;
        for (power, expected) in [(1, from_lean(a, b)), (2, from_lean(c, d))] {
            let mut actual = Cyc12::zero();
            for (k, &count) in counts.iter().enumerate() {
                for _ in 0..count {
                    actual = actual.add(&roots[(power * k) % 6]);
                }
            }
            if actual != expected {
                return Err(format!(
                    "moment {power} differs for {key}: Lean {:?}, Rust {:?}",
                    expected.a.map(|q| q.to_string()),
                    actual.a.map(|q| q.to_string())
                ));
            }
        }
        if key == CONTROL {
            assert_eq!([a, b, c, d], [0, 0, 6, 0]);
        }
        if [a, b, c, d] == [0; 4] {
            lean_survivors.push(counts);
        }
    }
    if let Some(key) = rows.keys().next() {
        return Err(format!("unexpected histogram {key}"));
    }
    lean_survivors.sort();
    assert_eq!(lean_survivors, SURVIVORS);
    assert_eq!(census.zero_moment_histograms, lean_survivors);
    Ok(())
}

#[test]
fn source_bound_lean_moments_match_the_rust_census() {
    // Hash LF text so the check also works in a CRLF checkout.
    let module = include_str!("../../lean4/MUB/CubeFibers.lean");
    let oracle = include_str!("../../lean4/MUB/Tests/CubeFibersOracle.lean");
    for (source, expected) in [
        (
            module,
            "2ae886b605b4739fb8e4e9aeb6eec681a4af9e8059da5187a5f5fd36f5cf74d8",
        ),
        (
            oracle,
            "2e08c622bcbc37b5b01dec9add6791641996f84ba0875cfa65d330557c4c044b",
        ),
    ] {
        let digest = Sha256::digest(source.replace("\r\n", "\n"));
        assert_eq!(format!("{digest:x}"), expected);
    }
    assert_eq!(
        include_str!("../../lean4/lean-toolchain").trim(),
        "leanprover/lean4:v4.33.0"
    );
    check_oracle(FIXTURE).unwrap();
}

#[test]
fn rejects_a_changed_moment_and_missing_or_duplicate_keys() {
    let control_row = "3 0 0 3 0 0\t0 0\t6 0";
    let changed = FIXTURE.replace(control_row, "3 0 0 3 0 0\t0 0\t5 0");
    let error = check_oracle(&changed).unwrap_err();
    assert!(
        error.starts_with("moment 2 differs for 3 0 0 3 0 0:"),
        "{error}"
    );

    let omitted = FIXTURE
        .lines()
        .filter(|line| *line != control_row)
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(
        check_oracle(&omitted),
        Err(format!("missing histogram {CONTROL}"))
    );
    let duplicated = format!("{FIXTURE}{control_row}\n");
    assert_eq!(
        check_oracle(&duplicated),
        Err(format!("duplicate histogram {CONTROL}"))
    );
}
