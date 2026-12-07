use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use finite_qm::check::check_join;

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let join = args.next().map(PathBuf::from);
    let lean_dir = args.next().map(PathBuf::from);
    let monograph = args.next().map(PathBuf::from);
    let (Some(join), Some(lean_dir), Some(monograph)) = (join, lean_dir, monograph) else {
        eprintln!("usage: lean_join_check <claim_join.json> <lean-dir> <monograph.md>");
        return ExitCode::from(2);
    };
    match check_join(&join, &lean_dir, &monograph) {
        Ok(report) => {
            println!("claims: {}", report.claim_count);
            println!("mechanized: {}", report.mechanized);
            println!("sorry: no");
            println!("fenced-as-proved: no");
            println!("types: matched");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("lean join check failed: {err}");
            ExitCode::from(1)
        }
    }
}
