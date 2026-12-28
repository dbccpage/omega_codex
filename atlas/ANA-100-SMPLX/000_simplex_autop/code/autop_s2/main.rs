use omega_autop_s2::{self as s2, BoardSnapshot, FixtureCapability, Invocation};
use serde::Deserialize;
use std::{
    env,
    fs::{self, OpenOptions},
    io::{Read, Write},
    path::Path,
};

fn read(path: &str, max: usize) -> Result<String, String> {
    let f = fs::File::open(path).map_err(|e| e.to_string())?;
    let mut b = vec![];
    f.take(max as u64 + 1)
        .read_to_end(&mut b)
        .map_err(|e| e.to_string())?;
    if b.len() > max {
        return Err("file exceeds profile byte bound".into());
    }
    String::from_utf8(b).map_err(|e| e.to_string())
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fixture {
    board: BoardSnapshot,
    chord: bool,
}
fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() < 4 || !["eval", "run", "replay-fixture"].contains(&args[0].as_str()) {
        return Err("usage: autop-s2 eval|run|replay-fixture SOURCE ENTRY INPUT [--fixture FILE] [--request N] [--fuel N] [--receipt FILE] [--out NEW_FILE]".into());
    }
    let (mut fixture, mut receipt, mut out) = (None, None, None);
    let (mut request, mut fuel) = (0, s2::MAX_STEPS);
    let mut seen = std::collections::BTreeSet::new();
    let mut i = 4;
    while i < args.len() {
        let flag = &args[i];
        if !seen.insert(flag) {
            return Err("duplicate option".into());
        }
        let v = args.get(i + 1).ok_or("missing option value")?;
        match flag.as_str() {
            "--fixture" => fixture = Some(v.as_str()),
            "--receipt" => receipt = Some(v.as_str()),
            "--out" => out = Some(v.as_str()),
            "--request" => request = v.parse().map_err(|_| "invalid request")?,
            "--fuel" => fuel = v.parse().map_err(|_| "invalid fuel")?,
            _ => return Err("unknown option".into()),
        }
        i += 2;
    }
    if args[0] == "eval" && fixture.is_some() {
        return Err("eval does not take a fixture".into());
    }
    if (args[0] == "replay-fixture") != receipt.is_some() {
        return Err("--receipt is required only for replay-fixture".into());
    }
    if args[0] != "eval" && fixture.is_none() {
        return Err("run/replay-fixture requires an independent host fixture".into());
    }
    // Reject overwriting and invalid output destinations before invoking effects.
    let mut output = if let Some(p) = out {
        Some(
            OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(Path::new(p))
                .map_err(|e| e.to_string())?,
        )
    } else {
        None
    };
    let source = read(&args[1], s2::MAX_SOURCE)?;
    let input = read(&args[3], s2::MAX_BYTES)?;
    let module = s2::compile(&source).map_err(|e| serde_json::to_string(&e).unwrap())?;
    let inv = Invocation {
        entry: &args[2],
        input_json: &input,
        request_id: request,
        fuel,
    };
    let mut cap = if let Some(f) = fixture {
        let f: Fixture = serde_json::from_str(&read(f, 4096)?).map_err(|e| e.to_string())?;
        Some(FixtureCapability::new(f.board, f.chord).map_err(|e| e.reason)?)
    } else {
        None
    };
    let fresh =
        s2::invoke(&module, inv, cap.as_mut()).map_err(|e| serde_json::to_string(&e).unwrap())?;
    let text = if let Some(path) = receipt {
        let saved = s2::Receipt::parse(&read(path, s2::MAX_BYTES)?).map_err(|e| e.reason)?;
        let v = s2::verify(&module, inv, &saved, cap.as_ref()).map_err(|e| e.reason)?;
        serde_json::json!({"verification":v,"basis":"fresh fixture replay; not historical authentication","fresh_sha256":fresh.sha256}).to_string()
    } else {
        fresh.to_json().map_err(|e| e.reason)?
    };
    if let Some(f) = &mut output {
        f.write_all(text.as_bytes()).map_err(|e| e.to_string())?;
        f.write_all(b"\n").map_err(|e| e.to_string())?;
    } else {
        println!("{text}");
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(2);
    }
}
