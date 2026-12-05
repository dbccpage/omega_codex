//! Opt-in replay of the published wall, its row margins and the isolated equality locus.
use std::path::PathBuf;

use omega_mub_math::{isolated_locus, isolated_wall, published_ratios};

#[test]
#[ignore = "requires the v1.3 Zenodo deposit and its extracted baseline evidence"]
fn published_deposit_matches_all_three_exact_certificates() {
    let outer = PathBuf::from(std::env::var_os("MUB_V13_ZIP").expect("set MUB_V13_ZIP"));
    let evidence = PathBuf::from(std::env::var_os("MUB_V1_EVIDENCE").expect("set MUB_V1_EVIDENCE"));

    let psd = isolated_wall::verify_t0_psd_certificate_dir(&evidence, true).unwrap();
    assert!(psd.accepted);
    assert_eq!(
        (psd.kernel_columns, psd.positive_complement_rows),
        (71, 370)
    );
    eprintln!("Isolated wall: {psd:?}");

    let margins = published_ratios::verify_published_ratios_from_v13_zip(&outer).unwrap();
    assert!(margins.accepted && margins.bracket_holds);
    assert_eq!((margins.rows_checked, margins.worst_row), (370, 23));
    eprintln!("Published margins: {margins:?}");

    let ranks = isolated_locus::verify_isolated_ranks_from_v13_zip(&outer).unwrap();
    assert_eq!(ranks.len(), 3);
    for certificate in ranks {
        assert!(certificate.accepted);
        let values: Vec<_> = certificate.checks.iter().map(|check| check.rank).collect();
        assert_eq!(values, [1104, 734, 1470]);
        eprintln!("Isolated locus over {}: {values:?}", certificate.prime);
    }
}
