//! Independent endpoint oracle and the preserved concrete package/pin netlist.
use std::collections::{BTreeMap, BTreeSet};
pub const NETLIST: &str =
    include_str!("../../../../../../dag/derivations/integration/omega_products_2026-11-13/atpu_c5_netlist.tsv");
pub fn direct(h: u8, u: u8) -> u8 {
    let endpoints = [(0, 1), (1, 3), (3, 2), (2, 0), (0, 3)];
    let mut result = 0;
    for (e, (a, b)) in endpoints.into_iter().enumerate() {
        result |= (((h >> e) ^ (u >> a) ^ (u >> b)) & 1) << e;
    }
    let left = (h ^ (h >> 1) ^ (h >> 4)) & 1;
    let right = ((h >> 2) ^ (h >> 3) ^ (h >> 4)) & 1;
    result | (left << 5) | (right << 6) | ((left ^ right) << 7)
}
pub fn netlist(text: &str, h: u8, u: u8) -> Result<u8, String> {
    if h > 31 || u > 15 {
        return Err("input width".into());
    }
    let mut nets = BTreeMap::from([("GND", false)]);
    for (i, n) in ["h01", "h13", "h32", "h20", "h03"].into_iter().enumerate() {
        nets.insert(n, h & (1 << i) != 0);
    }
    for (i, n) in ["u0", "u1", "u2", "u3"].into_iter().enumerate() {
        nets.insert(n, u & (1 << i) != 0);
    }
    let mut pins = BTreeSet::new();
    let mut gates = 0;
    for row in text.lines().skip(1) {
        let v: Vec<_> = row.split('\t').collect();
        if v.len() != 8 {
            return Err("netlist columns".into());
        }
        if !["U1", "U2", "U3", "U4"].contains(&v[1]) {
            return Err("package name".into());
        }
        if ![
            ("1", "2", "3"),
            ("4", "5", "6"),
            ("9", "10", "8"),
            ("12", "13", "11"),
        ]
        .contains(&(v[2], v[4], v[6]))
        {
            return Err("XOR pin triple".into());
        }
        for pin in [v[2], v[4], v[6]] {
            if !pins.insert((v[1], pin)) {
                return Err("duplicate package pin".into());
            }
        }
        let a = *nets.get(v[3]).ok_or("undriven input")?;
        let b = *nets.get(v[5]).ok_or("undriven input")?;
        if nets.insert(v[7], a ^ b).is_some() {
            return Err("multiple net drivers".into());
        }
        if v[7] == "NC" && (v[1] != "U4" || v[2] != "12" || v[3] != "GND" || v[5] != "GND") {
            return Err("unused gate".into());
        }
        gates += 1;
    }
    if gates != 16 || pins.len() != 48 {
        return Err("incomplete netlist".into());
    }
    let mut out = 0;
    for (i, n) in ["r01", "r13", "r32", "r20", "r03", "sL", "sR", "sO"]
        .into_iter()
        .enumerate()
    {
        out |= u8::from(*nets.get(n).ok_or("missing output")?) << i;
    }
    Ok(out)
}
/// Translate named gate connections to Lean lets. Tests execute this, not a second handwritten circuit.
pub fn lean_network(text: &str) -> Result<String, String> {
    netlist(text, 0, 0)?;
    let mut s=String::from("def generated (h01 h13 h32 h20 h03 u0 u1 u2 u3 : Bool) : List Bool :=\n  let GND := false\n");
    for row in text.lines().skip(1) {
        let v: Vec<_> = row.split('\t').collect();
        for n in [v[3], v[5], v[7]] {
            if !n.bytes().all(|b| b.is_ascii_alphanumeric()) {
                return Err("invalid net name".into());
            }
        }
        s += &format!("  let {} := {} ^^ {}\n", v[7], v[3], v[5]);
    }
    s += "  [r01, r13, r32, r20, r03, sL, sR, sO]\n";
    Ok(s)
}
