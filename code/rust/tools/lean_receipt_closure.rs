//! Emit the repository import closure for a registered Lean module.

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::validate::lean_import_closure;
use std::process::ExitCode;

fn closure(module: &str) -> Result<J, String> {
    let source = Source::repo();
    let dag = J::parse(&source.read_text("dag/derivation_dag.json")?)?;
    let entry = dag
        .g("lean_inventory")
        .items()
        .iter()
        .find(|item| item.g("module").as_str() == Some(module))
        .ok_or_else(|| format!("Unregistered Lean module {module}"))?;
    let path = entry.g("source").as_str().ok_or("Missing source path")?;
    if !source.is_file(path) {
        return Err(format!("Missing Lean source {path}"));
    }
    let paths = lean_import_closure(&source, module);
    let entries = paths
        .iter()
        .map(|path| Ok((path.as_str(), J::Str(source.sha256(path)?))))
        .collect::<Result<Vec<_>, String>>()?;
    Ok(J::obj(entries))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [module] = args.as_slice() else {
        eprintln!("usage: lean_receipt_closure <registered-module>");
        return ExitCode::from(2);
    };
    match closure(module) {
        Ok(value) => {
            println!("{}", value.dumps_indent2(false));
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
