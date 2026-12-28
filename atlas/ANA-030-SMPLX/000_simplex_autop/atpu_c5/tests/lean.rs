use omega_atpu_c5::circuit;
use omega_autop_s1::digest;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .unwrap()
        .to_path_buf()
}
fn text(path: &Path) -> String {
    fs::read_to_string(path).unwrap().replace("\r\n", "\n")
}
fn command(root: &Path, args: &[&str]) -> (bool, String) {
    let o = Command::new("lake")
        .args(args)
        .current_dir(root)
        .output()
        .unwrap();
    (
        o.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
        .replace("\r\n", "\n"),
    )
}
fn closure(root: &Path, path: &str, hashes: &mut BTreeMap<String, String>) {
    if hashes.contains_key(path) {
        return;
    }
    let s = text(&root.join(path));
    hashes.insert(path.into(), digest(s.as_bytes()));
    if path.ends_with(".lean") {
        for line in s.lines().filter_map(|s| s.strip_prefix("import ")) {
            for m in line.split_whitespace() {
                let rel = m.replace('.', "/") + ".lean";
                let candidate = [
                    format!("lean4/Atpu/{rel}"),
                    format!("lean4/{rel}"),
                ]
                .into_iter()
                .find(|p| root.join(p).is_file());
                if let Some(p) = candidate {
                    closure(root, &p, hashes)
                } else {
                    assert!(["Std", "Lean", "Init"].contains(&m.split('.').next().unwrap()));
                }
            }
        }
    }
}
fn rust_sources(root: &Path, dir: &Path, hashes: &mut BTreeMap<String, String>) {
    for e in fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            rust_sources(root, &p, hashes)
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            closure(
                root,
                &p.strip_prefix(root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/"),
                hashes,
            );
        }
    }
}
fn netlist_proof(netlist: &str) -> String {
    format!("import AtpuC5Circuit\nopen AtpuC5Circuit WitnessedDifference.EditableChordSquare\n{}\ntheorem netlist_matches (h : EdgeBits) (u : Labels) :\n  generated h.e01 h.e13 h.e32 h.e20 h.e03 u.u0 u.u1 u.u2 u.u3 = bits (network h u) := by rfl\nset_option pp.fullNames true\n#eval IO.println \"BEGIN_NETLIST\"\n#check @netlist_matches\n#print axioms netlist_matches\n#eval IO.println \"END_NETLIST\"\n",circuit::lean_network(netlist).unwrap())
}

#[test]
#[ignore = "requires pinned Lean; required atpu_s4 gate explicitly enables this"]
fn real_lean_circuit_census_and_source_bound_theorems() {
    let root = root();
    let dir = root.join(format!(".lake/s4/circuit-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let (ok, out) = command(&root, &["build", "AtpuC5Circuit", "+AtpuC5Census:olean"]);
    fs::write(dir.join("build.log"), &out).unwrap();
    assert!(ok, "{out}");
    let (ok, out) = command(
        &root,
        &[
            "env",
            "lean",
            "--run",
            "fm/lean/Atpu/AtpuC5Census.lean",
        ],
    );
    assert!(ok, "{out}");
    fs::write(dir.join("census.tsv"), &out).unwrap();
    let mut rows = BTreeSet::new();
    for line in out.lines() {
        let v: Vec<u8> = line.split('\t').map(|s| s.parse().unwrap()).collect();
        assert_eq!(v.len(), 3);
        assert!(v[0] < 32 && v[1] < 16);
        assert!(rows.insert((v[0], v[1])));
        assert_eq!(v[2], circuit::direct(v[0], v[1]));
        assert_eq!(
            v[2],
            circuit::netlist(circuit::NETLIST, v[0], v[1]).unwrap()
        );
    }
    assert_eq!(rows.len(), 512);
    let generated = dir.join("Netlist.lean");
    let proof = netlist_proof(circuit::NETLIST);
    fs::write(&generated, &proof).unwrap();
    let (ok, netlog) = command(&root, &["env", "lean", generated.to_str().unwrap()]);
    fs::write(dir.join("netlist.log"), &netlog).unwrap();
    assert!(ok, "{netlog}");
    assert!(netlog.contains("does not depend on any axioms"));
    // Diagnostics can contain temporary paths. Store only the declaration's
    // exact checked type, between explicit audit markers.
    let netlist_statement = netlog
        .split("BEGIN_NETLIST\n")
        .nth(1)
        .unwrap()
        .split("END_NETLIST")
        .next()
        .unwrap()
        .lines()
        .take_while(|l| !l.contains("does not depend"))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(netlist_statement.starts_with("netlist_matches :"));
    let source = text(&root.join("fm/lean/Atpu/AtpuC5Circuit.lean"));
    for word in ["sorry", "axiom ", "unsafe ", "partial ", "native_decide"] {
        assert!(!source.contains(word), "forbidden proof token: {word}");
    }
    let names: Vec<_> = source
        .lines()
        .filter_map(|s| s.strip_prefix("theorem "))
        .map(|s| s.split_whitespace().next().unwrap().to_string())
        .collect();
    assert_eq!(names.len(), 7);
    let mut audit = String::from(
        "import AtpuC5Circuit\nset_option pp.fullNames true\nset_option pp.universes true\n",
    );
    for name in &names {
        audit+=&format!("#eval IO.println \"BEGIN:{name}\"\n#check @AtpuC5Circuit.{name}\n#print axioms AtpuC5Circuit.{name}\n#eval IO.println \"END:{name}\"\n");
    }
    let af = dir.join("Audit.lean");
    fs::write(&af, audit).unwrap();
    let (ok, audit) = command(&root, &["env", "lean", af.to_str().unwrap()]);
    assert!(ok, "{audit}");
    fs::write(dir.join("audit.log"), &audit).unwrap();
    let mut theorems = BTreeMap::new();
    for name in &names {
        let block = audit
            .split(&format!("BEGIN:{name}\n"))
            .nth(1)
            .unwrap()
            .split(&format!("END:{name}"))
            .next()
            .unwrap()
            .trim();
        let (statement, axioms) = if let Some((s, a)) = block.split_once("depends on axioms:") {
            let deps = a
                .trim()
                .trim_start_matches('[')
                .trim_end_matches(']')
                .split(',')
                .map(str::trim)
                .map(|s| s.split(".{").next().unwrap())
                .filter(|s| !s.is_empty())
                .collect::<Vec<_>>();
            assert!(
                deps.iter().all(|d| ["propext", "Quot.sound"].contains(d)),
                "{name}: {deps:?}"
            );
            // The quoted declaration name belongs to the axiom line, not the type.
            (
                s.lines().collect::<Vec<_>>()[..s.lines().count() - 1].join("\n"),
                deps,
            )
        } else {
            assert!(block.contains("does not depend on any axioms"));
            (
                block
                    .lines()
                    .take_while(|l| !l.contains("does not depend"))
                    .collect::<Vec<_>>()
                    .join("\n"),
                vec![],
            )
        };
        theorems.insert(
            format!("AtpuC5Circuit.{name}"),
            json!({"statement":statement,"axioms":axioms}),
        );
    }
    let mut mutants = Vec::new();
    for (name, old, new) in [
        ("left_input_dropped", "9\tr01\t10\tr13", "9\tr01\t10\tr01"),
        (
            "right_input_dropped",
            "12\tr32\t13\tr20",
            "12\tr32\t13\tr32",
        ),
        ("edge_order_changed", "4\th01\t5\tg01", "4\th13\t5\tg01"),
    ] {
        let mutant = circuit::NETLIST.replace(old, new);
        assert_ne!(mutant, circuit::NETLIST);
        let witness = (0..32)
            .flat_map(|h| (0..16).map(move |u| (h, u)))
            .find(|&(h, u)| circuit::netlist(&mutant, h, u).unwrap() != circuit::direct(h, u))
            .unwrap();
        let file = dir.join(format!("{name}.lean"));
        fs::write(&file, netlist_proof(&mutant)).unwrap();
        let (ok, log) = command(&root, &["env", "lean", file.to_str().unwrap()]);
        fs::write(dir.join(format!("{name}.log")), &log).unwrap();
        assert!(
            !ok && log.contains("rfl")
                && !log.contains("Unknown identifier")
                && !log.contains("unexpected token"),
            "{log}"
        );
        mutants.push(json!({"name":name,"counterexample_edge_word":witness.0,"counterexample_label_word":witness.1,"status":"rejected_at_netlist_matches"}));
    }
    let mut hashes = BTreeMap::new();
    closure(
        &root,
        "fm/lean/Atpu/AtpuC5Census.lean",
        &mut hashes,
    );
    for file in [
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "code/rust/Cargo.toml",
        "code/rust/Cargo.lock",
        "anomalon/omega_engine/operations/operations/cicd/gates.toml",
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5/Cargo.toml",
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5_protocol/Cargo.toml",
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5_firmware/Cargo.toml",
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5_firmware/build.rs",
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5_firmware/memory.x",
        "dag/derivations/integration/omega_products_2026-11-13/atpu_c5_netlist.tsv",
    ] {
        closure(&root, file, &mut hashes);
    }
    for dir in [
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5",
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5/tests",
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5_protocol",
        "atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5_firmware",
    ] {
        rust_sources(&root, &root.join(dir), &mut hashes);
    }
    let receipt = json!({"schema":"omega.atpu.c5.lean.v1","lean_version":"4.33.0","theorems":theorems,
        "netlist_matches":{"statement":netlist_statement,"axioms":[],"generated_source_lf_sha256":digest(proof.as_bytes())},
        "source_hashes_lf_sha256":hashes,"census_rows":512,"mutations":mutants,"physical_measurements":0});
    let path = root.join(concat!(
        "anomalon/omega_engine/operations/operations/cicd/receipts/u0_decision_memory/",
        "s4_circuit_lean_receipt.json",
    ));
    fs::write(
        dir.join("receipt.json"),
        serde_json::to_string_pretty(&receipt).unwrap() + "\n",
    )
    .unwrap();
    if std::env::var("OMEGA_S4_REVIEW_RECORD_RECEIPTS").as_deref() == Ok("1") {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(
            &path,
            serde_json::to_string_pretty(&receipt).unwrap() + "\n",
        )
        .unwrap();
    } else {
        let saved: Value = serde_json::from_str(&text(&path)).unwrap();
        assert_eq!(
            receipt, saved,
            "S4 receipt/source mismatch; historical evidence must not be refreshed silently"
        );
    }
    println!(
        "{}",
        json!({"status":"passed","census_rows":512,"authored_theorems":7,"generated_netlist_theorems":1,"semantic_netlist_mutants":3,"physical_measurements":0})
    );
}
