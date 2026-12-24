//! Binary entry point for the Omniversal AutoP Trace Compiler.
//!
//! Generates 10,000 mathematically rigorous reasoning traces across
//! 10 domains (l030–l039) and writes them to `autop_reasoning_seeds.jsonl`.
//!
//! Usage: cargo run --bin synthesize_kaggle_data [seed] [output_path]

use anomalon_core::ascent::lambdas::l040::synthetic_autop_generator::AutoPCompiler;

fn main() {
    let args: Vec<String> = std::env::args().collect();

    let seed: u64 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(42);

    let output_path = args
        .get(2)
        .map(|s| s.as_str())
        .unwrap_or("autop_reasoning_seeds.jsonl");

    eprintln!("========================================");
    eprintln!(" Omniversal AutoP Trace Compiler v1.0");
    eprintln!(" Anomalon Kernel — UROS Ascent Tower");
    eprintln!("========================================");
    eprintln!("Seed: {}", seed);
    eprintln!("Output: {}", output_path);
    eprintln!();

    let mut compiler = AutoPCompiler::new(seed);

    eprintln!("[1/11] Generating Biology traces (l030)...");
    compiler.generate_biology();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[2/11] Generating Algebra traces (l031)...");
    compiler.generate_algebra();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[3/11] Generating Thermodynamics traces (l032)...");
    compiler.generate_thermodynamics();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[4/11] Generating Economics traces (l033)...");
    compiler.generate_economics();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[5/11] Generating Linguistics traces (l034)...");
    compiler.generate_linguistics();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[6/11] Generating Epistemics traces (l035)...");
    compiler.generate_epistemics();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[7/11] Generating Neuroscience traces (l036)...");
    compiler.generate_neuroscience();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[8/11] Generating Oncology traces (l037)...");
    compiler.generate_oncology();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[9/11] Generating Materials traces (l038)...");
    compiler.generate_materials();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!("[10/11] Generating Chaos traces (l039)...");
    compiler.generate_chaos();
    eprintln!("        {} traces", compiler.trace_count());

    eprintln!();
    eprintln!("[11/11] Writing JSONL to {}...", output_path);
    match compiler.write_jsonl(output_path) {
        Ok(n) => {
            eprintln!();
            eprintln!("========================================");
            eprintln!(" COMPLETE: {} traces written", n);
            eprintln!(" File: {}", output_path);
            eprintln!("========================================");
        }
        Err(e) => {
            eprintln!("ERROR: Failed to write JSONL: {}", e);
            std::process::exit(1);
        }
    }
}
