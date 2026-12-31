use std::io::{Read, Write};

fn main() -> std::process::ExitCode {
    let mut raw = Vec::new();
    let limit = sg::infrastructure::MAX_REQUEST_BYTES as u64 + 1;
    if std::io::stdin().take(limit).read_to_end(&mut raw).is_err() {
        return std::process::ExitCode::from(2);
    }
    let response = sg::infrastructure::handle(&raw);
    if writeln!(std::io::stdout(), "{response}").is_err() {
        return std::process::ExitCode::from(2);
    }
    std::process::ExitCode::SUCCESS
}
