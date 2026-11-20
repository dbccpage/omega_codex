//! Custody of relocated evidence; LGGR-C35 remains the active receipt-replay claim.
use serde_json::Value;
use sha2::{Digest, Sha256};

#[test]
fn relocated_receipts_and_proposal_preserve_bytes() {
    let root = lggr_derivations::repo::Root;
    let manifest:Value=serde_json::from_str(&std::fs::read_to_string(root.join("dag/derivations/07_host_and_evidence/evidence_relocation.json")).unwrap()).unwrap();
    let rows=manifest["files"].as_array().unwrap();
    assert_eq!(rows.len(),112);
    let mut destinations=std::collections::BTreeSet::new();
    for row in rows {
        let path=row["destination"].as_str().unwrap();
        assert!(path.starts_with("dag/derivations/"));
        assert!(destinations.insert(path));
        let bytes=std::fs::read(root.join(path)).unwrap();
        assert_eq!(format!("{:x}",Sha256::digest(bytes)),row["sha256"].as_str().unwrap(),"{path}");
        assert!(!root.join(row["source"].as_str().unwrap()).exists());
    }
    assert!(!root.join("receipts").exists());
    assert!(!root.join("proposals").exists());
    let dag:Value=serde_json::from_str(&std::fs::read_to_string(root.join("dag/derivation_dag.json")).unwrap()).unwrap();
    let node=dag["nodes"].as_array().unwrap().iter().find(|n|n["id"]=="LGGR-C35").unwrap();
    assert!(node["sources"].as_array().unwrap().iter().any(|s|s=="dag/derivations/08_recorded_receipts/"));
    assert_eq!(manifest["proposal"]["status"],"UNADMITTED_PROPOSAL");
}
