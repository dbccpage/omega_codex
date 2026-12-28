use omega_autop_s1::*;
use std::io::{Read, Write};
use std::path::Path;
use std::time::Instant;

const USAGE: &str = "autop-s1 run SOURCE --chord 0|1 --request N [--out NEW_FILE]\n\
autop-s1 replay-fixture SOURCE RECEIPT --chord 0|1 --request N\n\
The chord belongs to the simulated observation service, not to the source program.\n\
replay-fixture checks against newly supplied fixture state; it does not authenticate history.";

fn bounded_text(path: &str, limit: usize) -> Result<String, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{path}: {e}"))?;
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() > limit {
        return Err(format!("{path}: input exceeds {limit} bytes"));
    }
    String::from_utf8(bytes).map_err(|_| format!("{path}: invalid UTF-8"))
}

fn run() -> Result<i32, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args == ["--help"] {
        println!("{USAGE}");
        return Ok(0);
    }
    let replay = match args.first().map(String::as_str) {
        Some("run") => false,
        Some("replay-fixture") => true,
        _ => return Err(USAGE.into()),
    };
    let required = if replay { 3 } else { 2 };
    if args.len() < required {
        return Err(USAGE.into());
    }
    let mut chord = None;
    let mut request_id = None;
    let mut out = None;
    let options = &args[required..];
    if options.len() % 2 != 0 {
        return Err(USAGE.into());
    }
    for pair in options.chunks_exact(2) {
        match pair[0].as_str() {
            "--chord" if chord.is_none() => {
                chord = Some(match pair[1].as_str() {
                    "0" => false,
                    "1" => true,
                    _ => return Err("--chord needs 0 or 1".into()),
                });
            }
            "--request" if request_id.is_none() => {
                if pair[1].is_empty() || !pair[1].bytes().all(|b| b.is_ascii_digit()) {
                    return Err("--request needs an unsigned integer".into());
                }
                request_id = Some(pair[1].parse::<u64>().map_err(|_| "request outside u64")?);
            }
            "--out" if !replay && out.is_none() => out = Some(pair[1].as_str()),
            _ => {
                return Err(format!(
                    "unknown, duplicate, or inapplicable option: {}",
                    pair[0]
                ))
            }
        }
    }
    let chord = chord.ok_or("missing --chord for fixture authority")?;
    let request_id = request_id.ok_or("missing --request")?;
    let source = bounded_text(&args[1], MAX_SOURCE_BYTES)?;
    let program = compile(&source).map_err(|e| e.to_string())?;
    let mut authority = FixtureAuthority::new(&program, chord);
    let started = Instant::now();
    let record = if replay {
        let record: Record = serde_json::from_str(&bounded_text(&args[2], MAX_RECEIPT_BYTES)?)
            .map_err(|e| e.to_string())?;
        if let Some(reading) = &record.payload.reading {
            authority
                .observe(&reading.request)
                .map_err(|e| format!("fixture observation refused: {e:?}"))?;
        }
        record
    } else {
        execute(&program, request_id, &mut authority)
    };
    let execution_ns = started.elapsed().as_nanos();
    let checking = Instant::now();
    let result = verify(&program, request_id, &record, &authority)
        .map_err(|e| format!("verification failed: {e}"))?;
    eprintln!(
        "verification={result:?} fixture_or_execution_ns={execution_ns} checker_ns={}",
        checking.elapsed().as_nanos()
    );
    if !replay {
        let json = serde_json::to_string_pretty(&record).map_err(|e| e.to_string())? + "\n";
        if let Some(path) = out {
            let mut file = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(Path::new(path))
                .map_err(|e| format!("{path}: {e}"))?;
            file.write_all(json.as_bytes()).map_err(|e| e.to_string())?;
        } else {
            print!("{json}");
        }
    } else {
        println!("{result:?} (fixture replay only)");
    }
    Ok(match record.payload.outcome {
        Outcome::Checked { .. } => 0,
        Outcome::Refused { .. } => 2,
        Outcome::Stopped { .. } => 3,
        Outcome::Unresolved { .. } => 4,
    })
}

fn main() {
    match run() {
        Ok(code) => std::process::exit(code),
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(1);
        }
    }
}
