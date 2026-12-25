//! Reproduce the proposal's digital circuit calculation from its committed TSV.
//! This checks combinational values and package pins, not electrical behaviour.
use omega_autop_s1::digest;
use std::collections::{BTreeMap, BTreeSet};

const NETLIST: &str =
    include_str!("../../../../../../dag/derivations/integration/omega_products_2026-11-13/atpu_c5_netlist.tsv");
const DESIGN: &str =
    include_str!("../../../../../../dag/derivations/integration/omega_products_2026-11-13/design_check.json");
const SVG: &[u8] =
    include_bytes!("../../../../../../dag/derivations/integration/omega_products_2026-11-13/atpu_c5_schematic.svg");

#[test]
fn committed_netlist_reproduces_all_512_input_cases_and_design_counts() {
    let design: serde_json::Value = serde_json::from_str(DESIGN).unwrap();
    assert_eq!(design["netlist_sha256"], digest(NETLIST.as_bytes()));
    assert_eq!(design["schematic_sha256"], digest(SVG));
    let mut rows = NETLIST.lines();
    assert_eq!(
        rows.next(),
        Some("gate\tchip\tin_a_pin\tin_a\tin_b_pin\tin_b\tout_pin\tout")
    );
    let gates: Vec<_> = rows
        .map(|line| {
            let row: Vec<_> = line.split('\t').collect();
            assert_eq!(row.len(), 8);
            row
        })
        .collect();
    assert_eq!(gates.len(), 16);
    let mut used_pins = BTreeSet::new();
    let mut gate_ids = BTreeSet::new();
    for row in &gates {
        assert!(matches!(row[1], "U1" | "U2" | "U3" | "U4"));
        let suffix = row[0].strip_prefix(row[1]).unwrap();
        let expected = match suffix {
            "A" => [1, 2, 3],
            "B" => [4, 5, 6],
            "C" => [9, 10, 8],
            "D" => [12, 13, 11],
            _ => panic!("unknown gate: {}", row[0]),
        };
        let actual = [row[2], row[4], row[6]].map(|s| s.parse::<u8>().unwrap());
        assert_eq!(actual, expected, "TI SN74HC86N gate pin group");
        for pin in actual {
            assert!(used_pins.insert((row[1], pin)), "duplicate package pin");
        }
        assert!(gate_ids.insert(row[0]));
    }
    assert_eq!(
        &gates[15],
        &vec!["U4D", "U4", "12", "GND", "13", "GND", "11", "NC"]
    );

    let endpoints = [(0, 1), (1, 3), (3, 2), (2, 0), (0, 3)];
    let edge_names = ["h01", "h13", "h32", "h20", "h03"];
    let residual_names = ["r01", "r13", "r32", "r20", "r03"];
    let mut zero_residuals = 0;
    let mut flat_faces = 0;
    for word in 0u8..32 {
        for labels in 0u8..16 {
            let mut nets = BTreeMap::from([("GND", false)]);
            for (e, name) in edge_names.into_iter().enumerate() {
                nets.insert(name, word & (1 << e) != 0);
            }
            for (v, name) in ["u0", "u1", "u2", "u3"].into_iter().enumerate() {
                nets.insert(name, labels & (1 << v) != 0);
            }
            for row in &gates {
                let value = nets[row[3]] ^ nets[row[5]];
                assert!(nets.insert(row[7], value).is_none(), "multiple drivers");
            }
            let expected: [bool; 5] = std::array::from_fn(|e| {
                let (a, b) = endpoints[e];
                (((word >> e) ^ (labels >> a) ^ (labels >> b)) & 1) == 1
            });
            for (e, name) in residual_names.into_iter().enumerate() {
                assert_eq!(nets[name], expected[e]);
            }
            let left = expected[0] ^ expected[1] ^ expected[4];
            let right = expected[2] ^ expected[3] ^ expected[4];
            assert_eq!(
                [nets["sL"], nets["sR"], nets["sO"]],
                [left, right, left ^ right]
            );
            zero_residuals += usize::from(expected == [false; 5]);
            flat_faces += usize::from(!left && !right);
        }
    }
    assert_eq!((zero_residuals, flat_faces), (16, 128));
    assert_eq!(design["input_cases"], 512);
    assert_eq!(design["disagreements"], 0);
    assert_eq!(design["zero_residual_pairs"], zero_residuals);
    assert_eq!(design["flat_face_pairs"], flat_faces);
    assert_eq!(design["used_xor_gates"], 15);
    assert_eq!(design["packages"], 4);
    assert_eq!(design["pin_groups_checked"], gate_ids.len());
    println!("Netlist: 512 digital inputs agree; 16 exact candidates, 128 flat-face inputs; all 16 pin groups match");
}
