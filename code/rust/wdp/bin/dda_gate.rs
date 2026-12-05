use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use engine_wdp::ddc::agent_contract::{
    render_rust_bytes, verify_bytes, DdaGateReceipt, GateVerdict,
};

fn admit_inputs(work: &[u8], proposal: &[u8]) -> Result<usize, String> {
    if work.is_empty() || proposal.is_empty() {
        return Err("work packet and proposal must both be non-empty".to_owned());
    }
    work.len()
        .checked_add(proposal.len())
        .ok_or_else(|| "packet widths overflowed".to_owned())
}

fn sum_defect_mass(receipt: &DdaGateReceipt) -> Result<usize, String> {
    let mut mass = 0usize;
    for defect in &receipt.per_defect {
        let row = defect
            .phi
            .checked_add(defect.gamma)
            .ok_or_else(|| format!("defect {} mass overflowed", defect.defect_id))?;
        mass = mass
            .checked_add(row)
            .ok_or_else(|| "defect mass overflowed".to_owned())?;
    }
    let _counted = receipt
        .per_defect
        .len()
        .checked_add(receipt.packet_refs.len())
        .ok_or_else(|| "receipt census overflowed".to_owned())?;
    Ok(mass)
}

fn admit_receipt(receipt: &DdaGateReceipt) -> Result<usize, String> {
    if receipt.render_allowed != receipt.promotion_allowed {
        return Err("render_allowed must equal promotion_allowed".to_owned());
    }
    if receipt.promotion_allowed && receipt.gate_verdict != GateVerdict::Pass {
        return Err("promotion requires a Pass verdict".to_owned());
    }
    match receipt.authority_effect {
        "None" | "Refused" => {}
        other => return Err(format!("authority effect {other}")),
    }
    if receipt.authority_effect == "Refused" && receipt.promotion_allowed {
        return Err("a refused effect cannot promote".to_owned());
    }
    sum_defect_mass(receipt)
}

fn flag(args: &[String], name: &str) -> Result<PathBuf, String> {
    args.windows(2)
        .find(|pair| pair[0] == name)
        .map(|pair| PathBuf::from(&pair[1]))
        .ok_or_else(|| format!("missing required {name} PATH"))
}

fn write_receipt(receipt: &DdaGateReceipt, output: Option<&Path>) -> Result<(), String> {
    let raw = serde_json::to_string_pretty(receipt)
        .map_err(|error| format!("serialize receipt: {error}"))?
        + "\n";
    if let Some(path) = output {
        fs::write(path, raw).map_err(|error| format!("write {}: {error}", path.display()))
    } else {
        print!("{raw}");
        Ok(())
    }
}

fn run_render_rust(args: &[String], work_raw: &[u8], proposal_raw: &[u8]) -> Result<(), String> {
    let output = flag(args, "--output")?;
    let source = render_rust_bytes(work_raw, proposal_raw, &output)?;
    if let Some(parent) = output.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| format!("create {}: {error}", parent.display()))?;
    }
    fs::write(&output, source).map_err(|error| format!("write {}: {error}", output.display()))
}

fn run_verify(args: &[String], work_raw: &[u8], proposal_raw: &[u8]) -> Result<(), String> {
    let receipt = verify_bytes(work_raw, proposal_raw)?;
    admit_receipt(&receipt)?;
    let receipt_path = args
        .windows(2)
        .find(|pair| pair[0] == "--receipt")
        .map(|pair| Path::new(&pair[1]));
    write_receipt(&receipt, receipt_path)
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    let command = args.get(1).map(String::as_str).ok_or_else(|| {
        "usage: dda_gate verify|render-rust --work-packet PATH --proposal PATH".to_string()
    })?;
    let work_path = flag(&args, "--work-packet")?;
    let proposal_path = flag(&args, "--proposal")?;
    let work_raw =
        fs::read(&work_path).map_err(|error| format!("read {}: {error}", work_path.display()))?;
    let proposal_raw = fs::read(&proposal_path)
        .map_err(|error| format!("read {}: {error}", proposal_path.display()))?;

    admit_inputs(&work_raw, &proposal_raw)?;
    match command {
        "verify" => run_verify(&args, &work_raw, &proposal_raw),
        "render-rust" => run_render_rust(&args, &work_raw, &proposal_raw),
        other => Err(format!(
            "unknown command {other:?}; expected verify|render-rust"
        )),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("dda_gate: {error}");
            ExitCode::from(2)
        }
    }
}
