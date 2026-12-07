use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use finite_qm::check::check_dag;

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let dag = args.next().map(PathBuf::from);
    let monograph = args.next().map(PathBuf::from);
    let (Some(dag), Some(monograph)) = (dag, monograph) else {
        eprintln!("usage: dag_check <dag.json> <monograph.md>");
        return ExitCode::from(2);
    };
    match check_dag(&dag, &monograph) {
        Ok(report) => {
            println!("nodes: {}", report.node_count);
            println!("edges: {}", report.edge_count);
            println!("acyclic: yes");
            println!("ids: unique");
            println!("monograph: matched");
            println!("inert-identification: no");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("dag check failed: {err}");
            ExitCode::from(1)
        }
    }
}
