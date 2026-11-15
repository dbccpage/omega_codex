//! The DAG builder and the `artifacts.rust_modules` key (no Python counterpart).
//!
//! * a rebuild of a rebuilt DAG changes nothing;
//! * `rust_modules` survives a rebuild on a node the builder writes from its tables, on a
//!   TFQ node, and on a node it leaves alone;
//! * the validator accepts `rust_modules` whose paths exist and refuses a missing path, an
//!   entry that is not a path, and a value that is not a list.
//!
//! Nothing here writes to dag/derivation_dag.json.

mod common;

use checks_g03::build_dag::{dag_text, rebuild, rebuild_report, summary, INPUTS_REL};
use checks_g03::pyjson::J;
use checks_g03::source::Source;
use common::*;

const EXISTING_MODULE: &str = "code/rust/src/wdp/obstruction.rs";

fn inputs() -> J {
    J::parse(&Source::repo().read_text(INPUTS_REL).unwrap()).unwrap()
}

fn set_rust_modules(data: &mut J, id: &str, value: J) {
    node(data, id).get_mut("artifacts").unwrap().set("rust_modules", value);
}

#[test]
fn rebuild_is_idempotent_and_keeps_the_node_set() {
    let (src, inputs, before) = (Source::repo(), inputs(), canonical());
    let once = rebuild(&before, &inputs, &src).unwrap();
    let twice = rebuild(&once, &inputs, &src).unwrap();
    assert!(dag_text(&once) == dag_text(&twice), "a second rebuild changed the DAG");
    let report = rebuild_report(&before, &once);
    assert!(report.removed.is_empty() && report.added.is_empty(), "{:?} {:?}", report.removed, report.added);
    let census = summary(&once);
    for (field, key) in [("total_nodes", "nodes"), ("total_edges", "edges")] {
        assert_eq!(census.g(field).as_i64(), Some(before.g(key).items().len() as i64));
    }
    for id in ["DER-20", "DER-338", "DER-339", "DER-340", "DER-341", "DER-342", "DER-345", "DER-346", "DER-347", "DER-360", "DER-361", "DER-362", "TFQ-0536", "TFQ-0537"] {
        let find = |dag: &J| dag.g("nodes").items().iter().find(|n| n.g("id").as_str() == Some(id)).cloned();
        assert!(find(&before).is_some(), "{id}");
        assert_eq!(find(&before), find(&once), "{id}");
    }
    for module in ["WitnessedDifference.EditableChordSquare", "WitnessedDifference.HiddenChordSquare",
        "WitnessedDifference.PricedHiddenChordSquare", "PricedObservation", "WitnessedDifference.WitnessRoleAdapter", "IncidenceBudgets", "WitnessedDifference.PathSumExtensions", "WitnessedDifference.QuadraticPathSum", "IncidenceGraphBudgets", "WitnessedDifference.FamilyRelations", "WitnessedDifference.ComponentHolonomy"]
    {
        let find = |dag: &J| dag.g("lean_inventory").items().iter().find(|e| e.g("module").as_str() == Some(module)).cloned();
        assert!(find(&before).is_some(), "{module}");
        assert_eq!(find(&before), find(&once), "{module}");
    }
    let again = rebuild_report(&once, &twice);
    assert!(again.changed.is_empty() && !again.inventory_changed && !again.edges_changed);
}

#[test]
fn rust_modules_survive_a_rebuild() {
    let (src, inputs) = (Source::repo(), inputs());
    let plain = rebuild(&canonical(), &inputs, &src).unwrap();
    let mut tagged = canonical();
    let modules = J::strs(&[EXISTING_MODULE, "code/rust/src/wdp/cochains.rs"]);
    // DER-76 is written from the node table, TFQ-0601 from the papers, DER-01 is left alone
    let ids = ["DER-76", "TFQ-0601", "DER-01"];
    for id in ids {
        set_rust_modules(&mut tagged, id, modules.clone());
    }
    let mut rebuilt = rebuild(&tagged, &inputs, &src).unwrap();
    for id in ids {
        assert_eq!(node(&mut rebuilt, id).g("artifacts").g("rust_modules"), &modules, "{id}");
        // and that key is the only difference from a rebuild of the untagged DAG
        node(&mut rebuilt, id).get_mut("artifacts").unwrap().remove("rust_modules");
    }
    assert!(rebuilt == plain);
}

#[test]
fn validator_accepts_existing_rust_modules_and_refuses_others() {
    assert!(Source::repo().is_file(EXISTING_MODULE));
    let mut data = canonical();
    set_rust_modules(&mut data, "DER-01", J::strs(&[EXISTING_MODULE]));
    assert_canonical_counts(&validate(&data).unwrap());

    set_rust_modules(&mut data, "DER-01", J::strs(&[EXISTING_MODULE, "code/rust/src/no_such_module.rs"]));
    assert_eq!(
        validate(&data).unwrap_err(),
        "Node DER-01 references missing rust_module: code/rust/src/no_such_module.rs"
    );
    set_rust_modules(&mut data, "DER-01", J::Arr(vec![J::int(3)]));
    assert!(validate(&data).unwrap_err().contains("rust_modules entry that is not a path"));
    set_rust_modules(&mut data, "DER-01", J::s(EXISTING_MODULE));
    assert!(validate(&data).unwrap_err().contains("rust_modules must be a list"));
    set_rust_modules(&mut data, "DER-01", J::Arr(vec![]));
    assert!(validate(&data).is_ok());
}
