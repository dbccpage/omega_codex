use checks_g09::{
    lggr_synthetic_figures::{produce, verify},
    lggr_synthetic_render::render_all,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf};
fn hash(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 2 || args[0] != "--output" {
        return Err("usage: reproduce_lggr_synthetic_figures --output NEW_DIRECTORY".into());
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../..");
    let original =
        root.join("dag/derivations/09_information/lggr_i_p2_synthetic_figures/original_capture");
    let raw = fs::read(original.join("original_execution.json"))?;
    let c: Value = serde_json::from_slice(&raw)?;
    let bytes = fs::read(original.join("original_arrays.bin"))?;
    let r = produce();
    let stats = verify(&r, &c, &bytes)?;
    let target = PathBuf::from(&args[1]);
    // Never overwrite prior evidence. Choose a fresh output directory to rerun.
    if target.exists() {
        return Err(
            "output directory already exists; retain it and choose a fresh directory".into(),
        );
    }
    fs::create_dir_all(&target)?;
    let mut records = vec![];
    let data = serde_json::to_vec_pretty(
        &json!({"schema":"omega_codex.lggr_p2_rust_output/1","values":r.values,"reference":r.reference,"empirical":false,"continuous_optimum_proved":false}),
    )?;
    fs::write(target.join("data.json"), &data)?;
    records.push(json!({"path":"data.json","bytes":data.len(),"sha256":hash(&data)}));
    let figures = render_all(&r);
    for (name, svg) in &figures {
        fs::write(target.join(name), svg)?;
        records.push(json!({"path":name,"bytes":svg.len(),"sha256":hash(svg.as_bytes())}));
    }
    let mut index=String::from("<!doctype html><meta charset=\"utf-8\"><title>LGGR I synthetic reproduction</title><style>body{font:16px Arial;margin:30px auto;max-width:1280px;background:#fafbfc;color:#253246}img{width:100%;margin:15px 0;border:1px solid #ddd}pre{white-space:pre-wrap}table{border-collapse:collapse;margin:24px 0}td,th{padding:8px;border:1px solid #ddd}</style><h1>LGGR I: synthetic figures and tables</h1><p>Independent Rust calculations. Original published paper and Matplotlib figures remain preserved. These finite synthetic models are not deployment measurements. Float calculations and grid optima do not discharge the separate real-analysis obligations.</p><p><a href=\"data.json\">Complete numerical data and original-source comparison pointers</a></p>");
    for name in [
        "publication.svg",
        "notebook_00.svg",
        "notebook_01.svg",
        "notebook_02.svg",
        "notebook_03.svg",
        "notebook_04.svg",
        "notebook_05.svg",
        "notebook_06.svg",
        "notebook_07.svg",
    ] {
        index.push_str(&format!(
            "<h2>{name}</h2><img src=\"{name}\" alt=\"{name}\">"
        ));
    }
    for key in ["nb02.comparison", "nb05.df_poe"] {
        let f = &r.values[key]["dataframe"];
        index.push_str(&format!("<h2>{key}</h2><table><tr>"));
        for c in f["columns"].as_array().unwrap() {
            index.push_str(&format!("<th>{}</th>", escape(c.as_str().unwrap())))
        }
        index.push_str("</tr>");
        for row in f["rows"].as_array().unwrap() {
            index.push_str("<tr>");
            for c in row.as_array().unwrap() {
                index.push_str(&format!(
                    "<td>{}</td>",
                    escape(
                        c.as_str()
                            .map(str::to_string)
                            .unwrap_or_else(|| c.to_string())
                            .as_str()
                    )
                ))
            }
            index.push_str("</tr>");
        }
        index.push_str("</table>");
    }
    fs::write(target.join("index.html"), &index)?;
    records.push(json!({"path":"index.html","bytes":index.len(),"sha256":hash(index.as_bytes())}));
    let mut inputs = vec![];
    for path in [
        "code/rust/src/checks/checks_g09/src/lggr_synthetic_figures.rs",
        "code/rust/src/checks/checks_g09/src/lggr_synthetic_render.rs",
        "code/rust/src/checks/checks_g09/src/bin/reproduce_lggr_synthetic_figures.rs",
        "code/rust/src/checks/checks_g09/src/activation_density.rs",
        "code/rust/src/checks/checks_g09/src/product_of_experts.rs",
        "code/rust/Cargo.lock",
    ] {
        let bytes = fs::read(root.join(path))?;
        inputs.push(json!({"path":path,"sha256":hash(&bytes)}));
    }
    let receipt = json!({"schema":"omega_codex.lggr_p2_rust_reproduction/1","capture_sha256":hash(&raw),"array_sha256":hash(&bytes),"source_commit":c["source_commit"],"checked_outputs":r.values.len(),"numbers":stats.scalar_numbers,"exact_atoms":stats.exact_atoms,"float_bit_differences":stats.float_bit_differences,"max_absolute_difference":stats.max_absolute_difference,"comparison_tolerance":"32 epsilon * max(1, abs(reference)); integer counts and strings exact","figures":figures.len(),"outputs":records,"implementation_inputs":inputs,"renderer":"Dependency-free deterministic SVG; new layout and heatmap, original Matplotlib layout preserved separately","complete_p2_import":false,"lggr_deletion_eligible":false});
    fs::write(
        target.join("receipt.json"),
        serde_json::to_vec_pretty(&receipt)?,
    )?;
    println!("{}", serde_json::to_string_pretty(&receipt)?);
    Ok(())
}
fn escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
