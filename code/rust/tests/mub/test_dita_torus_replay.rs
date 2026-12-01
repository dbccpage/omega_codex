use engine_number_theory::cyclotomic::Cyc24;
use num_rational::BigRational;
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};
use omega_mub::dita_torus_replay::{verify, Claim, Scope, CHUNKS};
use omega_mub::native::campaign::mub6_dita_seed_cover::{
    all_genuine_dita_seeds, dita_seed_triple_columns,
};
use omega_mub::native::exact::mub6_cover_run::gauge_fixed_torus_region;

#[derive(Deserialize)]
struct Receipt {
    claims: Vec<Claim>,
    sources_sha256: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct SourceEdition {
    previous_receipt_sha256: String,
    sources: BTreeMap<String, CurrentSource>,
}

#[derive(Deserialize)]
struct CurrentSource {
    path: String,
    sha256: String,
}

const HISTORICAL_RECEIPT: &str = include_str!(
    "../../../../dag/derivations/integration/dita_torus_replay/replay.omega-mub.json"
);

fn receipt() -> Receipt {
    serde_json::from_str(HISTORICAL_RECEIPT).unwrap()
}

#[test]
fn source_receipt_and_full_gauge_domain() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors()
        .find(|p| p.join("lakefile.toml").is_file()).expect("repository root");
    let edition: SourceEdition = serde_json::from_str(include_str!(
        "../../../../dag/derivations/integration/dita_torus_replay/current_sources.json"
    )).unwrap();
    assert_eq!(format!("{:x}", Sha256::digest(HISTORICAL_RECEIPT)), edition.previous_receipt_sha256);
    let historic = receipt().sources_sha256;
    assert!(historic.keys().eq(edition.sources.keys()), "every original source must be mapped");
    let sources: BTreeMap<_, _> = edition.sources.into_values().map(|entry| (entry.path, entry.sha256)).collect();
    assert_eq!(sources.len(), historic.len(), "each source needs its own current path");
    // Bind the executed arithmetic and basis definitions even when a receipt is shortened.
    for required in [
        "code/rust/Cargo.lock",
        "code/rust/math/number_theory/cyclotomic.rs",
        "code/rust/math/number_theory/rational.rs",
        "code/rust/core/kernel/interval.rs",
        "code/rust/sciences/physics/quantum_physics/mub/dita_torus_replay.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/d6_exact_curvature_cochain.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/mub6_cover.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/mub6_cover_run.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/mub6_cyclotomic_enclosure.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/mub6_dita_seed_cover.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/mub6_f6_chart.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/mub6_f6_external_b3.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/mub6_field.rs",
        "code/rust/sciences/physics/quantum_physics/mub/native/mub6_interval_cover.rs",
        "code/rust/tests/mub/test_dita_torus_replay.rs",
    ] {
        assert!(sources.contains_key(required), "missing replay source: {required}");
    }
    for (path, hash) in sources {
        assert_eq!(
            format!("{:x}", Sha256::digest(fs::read(root.join(&path)).unwrap())),
            hash,
            "{path}"
        );
    }
    let region = gauge_fixed_torus_region();
    let zero = BigRational::from_integer(0.into());
    let sixth = BigRational::new(1.into(), 6.into());
    assert!(region[0].lo() > &zero && region[0].sq().contains(&sixth));
    assert_eq!((region[1].lo(), region[1].hi()), (&zero, &zero));
    for side in &region[2..] {
        assert!(side.lo() < &zero && side.hi() > &zero);
        assert!(side.lo() * side.lo() >= sixth && side.hi() * side.hi() >= sixth);
    }
}

#[test]
fn six_seeds_and_their_neighborhoods() {
    let cases = receipt().claims;
    let mut seeds = all_genuine_dita_seeds();
    seeds.sort_unstable();
    assert_eq!(
        seeds,
        [
            (0, 8, 1),
            (0, 16, 2),
            (8, 0, 1),
            (8, 8, 2),
            (16, 0, 2),
            (16, 16, 1)
        ]
    );
    assert_eq!(cases.len(), 2 * seeds.len());
    let chunk_ids: Vec<_> = (0..CHUNKS).collect();
    for (dx, dy, qa) in seeds {
        let columns = dita_seed_triple_columns(dx, dy);
        for (j, column) in columns[..6].iter().enumerate() {
            for (k, entry) in column.iter().enumerate() {
                assert_eq!(*entry, Cyc24::from_int(i64::from(j == k)));
            }
        }
        for scope in [Scope::Point, Scope::Neighborhood] {
            let matches: Vec<_> = cases
                .iter()
                .filter(|c| (c.dx, c.dy, c.qa, c.scope) == (dx, dy, qa, scope))
                .collect();
            assert_eq!(matches.len(), 1);
            assert!(matches[0].min_gap_ticks >= 25_000_000);
            let result = verify(matches[0], &chunk_ids).unwrap();
            println!(
                "F6({dx},{dy}) Q{qa} {scope:?}: {} certified, {} off torus, {} unresolved, depth {}, min {} ticks",
                result.certified, result.off_torus, result.unresolved, result.max_local_depth, result.min_gap_ticks
            );
        }
    }
}

#[test]
fn rejects_incomplete_partition_and_invalid_claims() {
    let mut claim = receipt().claims.remove(0);
    let mut ids: Vec<_> = (0..CHUNKS).collect();
    assert!(verify(&claim, &ids[1..])
        .unwrap_err()
        .contains("expected 64 chunks"));
    ids[0] = 1;
    assert!(verify(&claim, &ids)
        .unwrap_err()
        .contains("duplicate chunk"));
    ids[0] = CHUNKS;
    assert!(verify(&claim, &ids)
        .unwrap_err()
        .contains("invalid or duplicate chunk"));
    ids[0] = 0;
    let measured = claim.min_gap_ticks;
    claim.min_gap_ticks = 0;
    assert!(verify(&claim, &ids)
        .unwrap_err()
        .contains("must be positive"));
    claim.min_gap_ticks = measured + 1;
    assert!(verify(&claim, &ids).unwrap_err().contains("exceeds replay"));
    claim.min_gap_ticks = 1;
    claim.certified -= 1;
    assert!(verify(&claim, &ids)
        .unwrap_err()
        .contains("counts disagree"));
    claim.qa = 3;
    assert!(verify(&claim, &ids)
        .unwrap_err()
        .contains("incorrect product basis"));
}
