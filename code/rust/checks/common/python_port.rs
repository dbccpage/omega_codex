//! Where the repository's former Python went: the Rust file that replaced each root script,
//! test and library (`scripts/`, `tests/`), and the kernel port of each `code/python/src`
//! module. Shared by the DAG migration and the generators that write DAG nodes, so they map
//! the same way. Lookups read the tree under the repository root; nothing is guessed: a
//! script or test maps only when exactly one check crate holds the file of the same name.

use std::path::Path;

/// `code/python/src/wdp/standalone_calculi` modules with no Rust port (their one function
/// returned its argument, a constant or a count of rows; see the kernel's
/// `wdp_standalone_calculi/mod.rs`).
pub const UNPORTED_PYTHON: [&str; 15] = [
    "additive_tensor",
    "cochain_transport",
    "complex_balancing",
    "context_reflection",
    "dagger_pairing",
    "distinct_image",
    "exact_progress",
    "faithful_rep",
    "finite_constraint",
    "finite_routing",
    "generative_history",
    "observer_descent",
    "process_comp",
    "relational_retention",
    "retention_choices",
];


fn find_unique(root: &Path, candidates: impl Iterator<Item = String>) -> Result<Option<String>, String> {
    let hits: Vec<String> = candidates.filter(|rel| root.join(rel).is_file()).collect();
    match hits.len() {
        0 => Ok(None),
        1 => Ok(Some(hits[0].clone())),
        _ => Err(format!("more than one Rust file could replace it: {}", hits.join(", "))),
    }
}

fn crate_names(directory: &Path) -> Vec<String> {
    let mut crates: Vec<String> = std::fs::read_dir(directory)
        .map(|rd| rd.filter_map(|e| e.ok()).filter(|e| e.path().is_dir()).map(|e| e.file_name().to_string_lossy().into_owned()).collect())
        .unwrap_or_default();
    crates.sort();
    crates
}

const CHECKS: &str = "code/rust/checks";
const FORMER_CHECKS: &str = "code/rust/src/checks";

pub fn check_crates(root: &Path) -> Vec<String> {
    crate_names(&root.join(CHECKS))
}

fn map_repo_test(root: &Path, name: &str) -> Result<Option<String>, String> {
    let lookup = |directory: &str| {
        let crates = crate_names(&root.join(directory));
        find_unique(root, crates.iter().map(|c| format!("{directory}/{c}/tests/{name}.rs")))
    };
    if !root.join(CHECKS).is_dir() {
        return lookup(FORMER_CHECKS);
    }
    let Some(current) = lookup(CHECKS)? else { return Ok(None) };
    if let Some(retired) = lookup(FORMER_CHECKS)? {
        return Err(format!("more than one Rust file could replace it: {current}, {retired}"));
    }
    Ok(Some(current))
}

/// The kernel package of a `code/python/src/` path and the rest of the path.
pub fn kernel_package(rest: &str) -> (&'static str, &str) {
    for (py, rs) in [
        ("wdp/genesis_bridges/", "wdp_genesis_bridges"),
        ("wdp/quantum_supplements/", "sciences/physics/quantum_physics/supplements"),
        ("wdp/standalone_calculi/", "wdp_standalone_calculi"),
        ("wdp", "wdp"),
        ("po", "po"),
        ("sciences/physics/quantum_physics/foundations/gauge_selection", "sciences/physics/quantum_physics/foundations/gauge_selection"),
    ] {
        if let Some(tail) = rest.strip_prefix(py) {
            return (rs, tail);
        }
    }
    ("", rest)
}

/// The kernel source file that ports a `code/python/src/...py` module, if there is one.
pub fn map_kernel_source(root: &Path, py: &str) -> Option<String> {
    let rest = py.strip_prefix("code/python/src/")?.strip_suffix(".py")?;
    let (pkg, tail) = kernel_package(rest);
    if pkg.is_empty() {
        return None;
    }
    let tail = if tail == "core" { "core_types" } else { tail };
    let module = tail.rsplit('/').next().unwrap_or(tail);
    if (pkg == "wdp_standalone_calculi" && UNPORTED_PYTHON.contains(&module)) || (pkg == "wdp_genesis_bridges" && module == "history_coherence") {
        return None;
    }
    if pkg == "wdp_standalone_calculi" && module == "future_compression" {
        // an alias of two functions of the genesis_bridges port
        return Some("code/rust/wdp_genesis_bridges/observer_future_compression.rs".into());
    }
    let direct = format!("code/rust/src/{pkg}{tail}.rs");
    if root.join(&direct).is_file() {
        return Some(direct);
    }
    // a module merged into a sibling: the sibling that names it (its doc comment says which
    // Python module it ports), else the package's mod.rs when that names it
    let dir = format!("code/rust/src/{pkg}");
    let mut files: Vec<String> = std::fs::read_dir(root.join(&dir))
        .map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.file_name().to_string_lossy().into_owned()).filter(|n| n.ends_with(".rs")).collect())
        .unwrap_or_default();
    files.sort_by_key(|n| (n == "mod.rs", n.clone()));
    let names = |text: &str| {
        text.match_indices(module).any(|(at, _)| {
            let b = text.as_bytes();
            let before = at == 0 || !(b[at - 1].is_ascii_alphanumeric() || b[at - 1] == b'_');
            let end = at + module.len();
            let after = end >= b.len() || !(b[end].is_ascii_alphanumeric() || b[end] == b'_');
            before && after
        })
    };
    files.into_iter().map(|f| format!("{dir}{f}")).find(|rel| std::fs::read_to_string(root.join(rel)).is_ok_and(|t| names(&t)))
}

/// The kernel port test target that tests a `code/python/src/...py` module.
pub fn map_kernel_test(py: &str) -> Result<Option<String>, String> {
    let rest = py.strip_prefix("code/python/src/").and_then(|r| r.strip_suffix(".py")).ok_or("not a code/python module")?;
    let (pkg, tail) = kernel_package(rest);
    let target = match pkg {
        "wdp_genesis_bridges" => "genesis_bridges",
        "sciences/physics/quantum_physics/supplements" => "quantum_supplements",
        "wdp_standalone_calculi" if UNPORTED_PYTHON.contains(&tail) => return Ok(None),
        // an alias of two genesis_bridges functions, tested with that port
        "wdp_standalone_calculi" if tail == "future_compression" => "genesis_bridges",
        "wdp_standalone_calculi" => "standalone_calculi",
        "wdp" => "wdp",
        "po" | "sciences/physics/quantum_physics/foundations/gauge_selection" => "po",
        _ => return Err("no kernel package for it".into()),
    };
    Ok(Some(format!("code/rust/tests/port/{target}.rs")))
}

/// The Rust check that replaced one entry of `python_checks`: `Ok(None)` when the entry has
/// no Rust replacement (see [`UNPORTED_PYTHON`]).
pub fn map_check(root: &Path, py: &str) -> Result<Option<String>, String> {
    if py.starts_with("code/python/") {
        return map_kernel_test(py);
    }
    map_repo_python(root, py)?.map(Some).ok_or_else(|| format!("{py}: no Rust file replaces it"))
}

/// The Rust file that replaced a root Python script, test or library of this repository.
pub fn map_repo_python(root: &Path, py: &str) -> Result<Option<String>, String> {
    let parts: Vec<&str> = py.split('/').collect();
    let stem = |f: &str| f.strip_suffix(".py").map(str::to_string);
    match parts.as_slice() {
        ["scripts", file] => {
            let Some(name) = stem(file) else { return Ok(None) };
            let current = crate_names(&root.join(CHECKS));
            let former = crate_names(&root.join(FORMER_CHECKS));
            let lookup = |suffix: &str| {
                let current_paths = current.iter().map(|c| format!("{CHECKS}/{c}{suffix}/{name}.rs"));
                let former_paths = former.iter().map(|c| format!("{FORMER_CHECKS}/{c}/src{suffix}/{name}.rs"));
                find_unique(root, current_paths.chain(former_paths))
            };
            match lookup("/bin")? {
                Some(bin) => Ok(Some(bin)),
                None => lookup(""),
            }
        }
        ["tests", file] => {
            let Some(name) = stem(file) else { return Ok(None) };
            map_repo_test(root, &name)
        }
        ["code", "trotter_characteristic_polynomials.py"] => map_repo_python(root, "scripts/trotter_characteristic_polynomials.py"),
        ["code", "python", ..] => Ok(map_kernel_source(root, py)),
        _ => Ok(None),
    }
}
