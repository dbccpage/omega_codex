#![allow(dead_code)]
mod archive_io;
mod quaternionic_obstructions;
use num_rational::BigRational;
use quaternionic_obstructions::circles_compact_cover::{
    propose_leaf_witness, verify_leaf_independently, CayleyChart,
};
use quaternionic_obstructions::pluecker_kernel::exact_measurements_s;
use serde::Deserialize;
use serde_json::json;
use std::io::{self, BufRead};

#[derive(Deserialize)]
struct Request {
    label: String,
    chart: String,
    l: u8,
    sign: i8,
    lo: String,
    hi: String,
    #[serde(default)]
    optional: bool,
}

fn main() -> Result<(), String> {
    let measurements = exact_measurements_s();
    for line in io::stdin().lock().lines() {
        let req: Request =
            serde_json::from_str(&line.map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        let chart = CayleyChart::from_tag(&req.chart)?;
        let lo: BigRational = req.lo.parse().map_err(|_| "invalid lower endpoint")?;
        let hi: BigRational = req.hi.parse().map_err(|_| "invalid upper endpoint")?;
        let certify = || -> Result<_, String> {
            let witness = propose_leaf_witness(chart, req.l, req.sign, &lo, &hi, &measurements)?;
            let proof = verify_leaf_independently(
                chart, req.l, req.sign, &lo, &hi, 0, &witness, &measurements, None,
            )?;
            Ok(json!({"label":req.label, "selected_rows":witness.selected_rows, "proof":proof}))
        };
        match certify() {
            Ok(row) => println!("{row}"),
            Err(reason) if req.optional => println!("{}", json!({"label":req.label,"refusal":reason})),
            Err(reason) => return Err(reason),
        }
    }
    Ok(())
}
