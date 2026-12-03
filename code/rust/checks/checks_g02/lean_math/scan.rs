//! Index the bytes of one regular Lean source in an immutable Git tree.
use super::{
    compile_reviewed, compiler_at, generate, git, lean, output, registered_locations_at,
    resolve_revision, sha256_hex, text, Group, Result, TempDir, REVIEWED,
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs, path::Path};

fn blob_at(revision: &str, path: &str) -> Result<Option<String>> {
    let row = git(&[
        "ls-tree",
        "--full-tree",
        "-z",
        revision,
        "--",
        &format!(":(top,literal){path}"),
    ])?;
    if row.is_empty() {
        return Ok(None);
    }
    let (entry, name) = std::str::from_utf8(&row)?
        .trim_end_matches('\0')
        .split_once('\t')
        .ok_or("malformed Git tree entry")?;
    let fields: Vec<_> = entry.split(' ').collect();
    match fields.as_slice() {
        ["100644" | "100755", "blob", oid] if name == path => Ok(Some((*oid).into())),
        _ => Err(format!("expected a regular Git blob at {path}").into()),
    }
}

fn source_pin(revision: &str, source: &Path) -> Result<Value> {
    for parent in source.ancestors().skip(1) {
        let pin_path = parent.join("lean-toolchain");
        let path = pin_path
            .to_str()
            .ok_or("invalid toolchain path")?
            .replace('\\', "/");
        if let Some(oid) = blob_at(revision, &path)? {
            let pin = text(git(&["cat-file", "blob", &oid])?)?;
            return Ok(json!({"path": path, "pin": pin}));
        }
    }
    Err("missing root lean-toolchain".into())
}

fn translation(status: &str, reason: &str) -> Value {
    json!({"status": status, "reason": reason})
}

fn syntax_status(row: &Value) -> Result<Value> {
    let kind = row["kind"].as_str().ok_or("missing declaration kind")?;
    if kind == "Lean.Parser.Command.theorem" {
        return Ok(translation("proof", "theorem"));
    }
    if kind != "Lean.Parser.Command.definition" {
        return Ok(translation("unsupported", kind));
    }
    let modifiers = row["modifiers"]
        .as_array()
        .ok_or("missing declaration modifiers")?;
    for modifier in modifiers {
        if let Some(flag @ ("noncomputable" | "unsafe" | "partial" | "meta")) = modifier.as_str() {
            return Ok(translation("unsupported", flag));
        }
    }
    // A noncomputable section permits ordinary computable definitions as well.
    if row["section_modifiers"]
        .as_array()
        .ok_or("missing section modifiers")?
        .iter()
        .any(|m| m == "meta")
    {
        return Ok(translation("unsupported", "meta section"));
    }
    Ok(translation(
        "unreviewed",
        "outside the reviewed translation registry",
    ))
}

// Only run the compiler/exporter on the same reviewed source the generator accepts.
fn checked_statuses(
    dir: &Path,
    group: &Group,
    source: &[u8],
    rows: &[Value],
) -> Result<BTreeMap<String, Value>> {
    compile_reviewed(dir, group, source)?;
    let last = group
        .declarations
        .last()
        .ok_or("empty reviewed translation group")?;
    let checked = generate::translate(dir, group, last.0)?;
    let mut statuses = BTreeMap::new();
    for equation in checked.equations {
        let name = equation["name"].as_str().ok_or("missing exported name")?;
        if !rows
            .iter()
            .any(|row| row["name"] == name && row["kind"] == "Lean.Parser.Command.definition")
        {
            return Err(format!("reviewed definition missing from source index: {name}").into());
        }
        statuses.insert(
            name.into(),
            json!({"status":"supported", "rust_function":equation["rust_function"]}),
        );
    }

    // Probe the other definitions against the very same elaborated equation fragment.
    // Names are passed as data. Only registered symbols can receive a supported status.
    let mut candidates = Vec::new();
    for row in rows {
        let name = row["name"].as_str().ok_or("missing source name")?;
        if !statuses.contains_key(name) && syntax_status(row)?["status"] == "unreviewed" {
            candidates.push(name);
        }
    }
    if !candidates.is_empty() {
        fs::write(dir.join("names.json"), serde_json::to_vec(&candidates)?)?;
        let driver = format!(
            "import Lean\nimport {}\n{}\n{}\n#eval probeDefinitions `{}\n",
            group.module,
            include_str!("Export.lean"),
            include_str!("Probe.lean"),
            group.module
        );
        fs::write(dir.join("Probe.lean"), driver)?;
        let out = String::from_utf8(output(lean(dir).arg("Probe.lean"))?)?;
        let results: Vec<Option<String>> = serde_json::from_str(&out)?;
        if results.len() != candidates.len() {
            return Err("incomplete equation probe".into());
        }
        for (name, error) in candidates.into_iter().zip(results) {
            if let Some(reason) = error {
                statuses.insert(name.into(), translation("unsupported", &reason));
            }
        }
    }
    Ok(statuses)
}

fn index(requested_revision: &str, path: &str) -> Result<Value> {
    if !path.ends_with(".lean")
        || path.contains('\\')
        || Path::new(path).is_absolute()
        || path.split('/').any(|part| matches!(part, "" | "." | ".."))
    {
        return Err("expected a repository-relative .lean path with slash separators".into());
    }
    let revision = resolve_revision(requested_revision)?;
    let oid =
        blob_at(&revision, path)?.ok_or_else(|| format!("no tracked file {path} at {revision}"))?;
    let source = git(&["cat-file", "blob", &oid])?;
    std::str::from_utf8(&source)?;
    let digest = sha256_hex(&source);
    let package_pin = source_pin(&revision, Path::new(path))?;
    let scratch = TempDir::new("lean-math-index-")?;
    let dir = scratch.path().canonicalize()?;
    let compiler = compiler_at(&revision, &dir)?;
    fs::write(dir.join("Source.lean"), &source)?;
    fs::write(
        dir.join("Scan.lean"),
        include_str!("../../../../../governance/lean/math_ownership/Scan.lean"),
    )?;
    let raw = output(lean(&dir).args(["--run", "Scan.lean", "index", "Source.lean"]))?;
    let mut parsed: Value = serde_json::from_slice(&raw)?;
    let errors = parsed["stock_parser_errors"]
        .as_u64()
        .ok_or("missing parser error count")?;
    let gaps = parsed["unindexed"]
        .as_array()
        .ok_or("missing unindexed commands")?;
    let complete = errors == 0 && gaps.is_empty();
    let parse = json!({"status": if complete {"complete"} else {"partial"}, "error_count":errors,
        "diagnostics":parsed["diagnostics"], "unindexed_commands":gaps});
    let rows = parsed["declarations"]
        .as_array_mut()
        .ok_or("missing declarations")?;
    let group = REVIEWED
        .iter()
        .find(|group| group.sources.iter().any(|s| s.path == path));
    let module = group.map(|g| g.module);
    let source_review = match group {
        Some(g) if g.sha256 != digest => "digest_mismatch",
        Some(g) if registered_locations_at(&revision, g)?.len() != 1 => "ambiguous_paths",
        Some(_) => "reviewed",
        None => "unreviewed",
    };
    let mut statuses = BTreeMap::new();
    if let Some(g) = group.filter(|_| source_review == "reviewed" && complete) {
        statuses = checked_statuses(&dir, g, &source, rows)?;
    }
    for row in rows {
        let name = row["name"].as_str().ok_or("missing declaration name")?;
        row["translation"] = match statuses.remove(name) {
            Some(status) => status,
            None => syntax_status(row)?,
        };
    }
    Ok(json!({
        "schema": "lean_math.declaration_index.v1",
        "source": {"revision":revision,"path":path,"git_blob":oid,"sha256":digest,"registered_module":module,
            "review":source_review,"package_toolchain":package_pin,
            "imports":parsed["imports"], "implicit_init":parsed["implicit_init"]},
        "compiler":{"toolchain_path":"lean-toolchain","pin":compiler.pin,"version":compiler.version,"git_commit":compiler.commit},
        "parse":parse, "declarations": parsed["declarations"]
    }))
}

pub(super) fn run(revision: &str, path: &str, check: Option<&Path>) -> Result<()> {
    let canonical = serde_json::to_string_pretty(&index(revision, path)?)? + "\n";
    if let Some(expected) = check {
        if fs::read(expected)? != canonical.as_bytes() {
            return Err(format!("declaration index differs from {}", expected.display()).into());
        }
    }
    print!("{canonical}");
    Ok(())
}
