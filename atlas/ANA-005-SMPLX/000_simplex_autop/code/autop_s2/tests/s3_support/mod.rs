//! Source-bound audit for S3's authored Lean theorems and semantic mutants.
//! Normal verification never rewrites committed evidence.
use omega_autop_s1::digest;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
    time::Instant,
};

const LEAN: &str = "lean4/AutoP";
const RECEIPT: &str = concat!(
    "anomalon/omega_engine/operations/operations/cicd/receipts/u0_decision_memory/",
    "s3_lean_receipt.json",
);
const MODULES: &[&str] = &["Values", "Relations", "Core", "Boundary", "Semantics"];

fn read(root: &Path, path: &str) -> String {
    fs::read_to_string(root.join(path))
        .unwrap()
        .replace("\r\n", "\n")
}
fn source_closure(root: &Path, path: &str, hashes: &mut BTreeMap<String, String>) {
    if hashes.contains_key(path) {
        return;
    }
    let text = read(root, path);
    hashes.insert(path.to_owned(), digest(text.as_bytes()));
    for line in text.lines().filter_map(|l| l.strip_prefix("import ")) {
        for module in line.split_whitespace() {
            let rel = module.replace('.', "/") + ".lean";
            let own = format!("{LEAN}/{rel}");
            let legacy = format!("lean4/{rel}");
            if root.join(&own).is_file() {
                source_closure(root, &own, hashes);
            } else if root.join(&legacy).is_file() {
                source_closure(root, &legacy, hashes);
            } else {
                assert!(
                    ["Std", "Lean", "Init"].contains(&module.split('.').next().unwrap()),
                    "unaccounted dependency {module}"
                );
            }
        }
    }
}
fn hash_rust_tree(root: &Path, dir: &Path, hashes: &mut BTreeMap<String, String>) {
    let mut paths: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            hash_rust_tree(root, &path, hashes);
        } else if matches!(
            path.extension().and_then(|s| s.to_str()),
            Some("rs" | "autop" | "json")
        ) {
            let rel = path
                .strip_prefix(root)
                .unwrap()
                .to_string_lossy()
                .replace('\\', "/");
            hashes.insert(rel.clone(), digest(read(root, &rel).as_bytes()));
        }
    }
}
fn theorem_names(text: &str, namespace: &str) -> Vec<String> {
    text.lines()
        .filter_map(|line| {
            let line = line.trim().strip_prefix("@[simp] ").unwrap_or(line.trim());
            let declaration = line.strip_prefix("theorem ")?;
            let name = declaration.split_whitespace().next().unwrap();
            Some(format!("{namespace}.{name}"))
        })
        .collect()
}
fn lean(root: &Path, file: &Path) -> (bool, String) {
    let out = Command::new("lake")
        .args(["env", "lean"])
        .arg(file)
        .current_dir(root)
        .output()
        .unwrap();
    (
        out.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ),
    )
}
fn parse_audit(output: &str, names: &[String], allowed: &[&str]) -> BTreeMap<String, Value> {
    let mut statements = BTreeMap::new();
    for name in names {
        let block = output
            .split(&format!("BEGIN:{name}\n"))
            .nth(1)
            .unwrap()
            .split(&format!("END:{name}"))
            .next()
            .unwrap()
            .trim();
        let lines: Vec<_> = block.lines().collect();
        let axiom_start = lines
            .iter()
            .position(|l| {
                l.contains("depends on axioms") || l.contains("does not depend on any axioms")
            })
            .unwrap();
        let dependencies = lines[axiom_start..].join(" ");
        let axioms: BTreeSet<String> = if dependencies.contains("does not depend") {
            BTreeSet::new()
        } else {
            dependencies
                .split('[')
                .nth(1)
                .unwrap()
                .split(']')
                .next()
                .unwrap()
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|s| s.split(".{").next().unwrap().to_owned())
                .collect()
        };
        assert!(
            axioms.iter().all(|a| allowed.contains(&a.as_str())),
            "{name}: {axioms:?}"
        );
        statements.insert(
            name.clone(),
            json!({
                "statement":lines[..axiom_start].join("\n"),
                "axioms":axioms
            }),
        );
    }
    assert_eq!(statements.len(), names.len());
    statements
}

struct Mutant {
    name: &'static str,
    module: &'static str,
    from: &'static str,
    to: &'static str,
    theorem: &'static str,
    counterexample: &'static str,
    append_semantics: bool,
}
fn mutation_audit(root: &Path, dir: &Path) -> Vec<Value> {
    let mutations = [
        Mutant {name:"filter_removed",module:"Relations",from:"xs.filter p",to:"xs",theorem:"selection_membership",counterexample:"A nonempty input and constantly false predicate must select nothing.",append_semantics:false},
        Mutant {name:"projection_duplicates",module:"Relations",from:"if x ∈ tail then tail else x :: tail",to:"x :: tail",theorem:"canonical_nodup",counterexample:"Two equal projected rows must coalesce.",append_semantics:false},
        Mutant {name:"join_condition_removed",module:"Relations",from:"(ys.filter (on x)).map (project x)",to:"ys.map (project x)",theorem:"equijoin_membership",counterexample:"Singleton inputs with a false join predicate must produce no output.",append_semantics:false},
        Mutant {name:"receiver_replaced",module:"Core",from:".bind receiver (args.foldr Raw.bind body)",to:".bind (.lit .nat 0) (args.foldr Raw.bind body)",theorem:"receiver_lowering",counterexample:"A receiver literal 7 cannot lower to receiver literal 0.",append_semantics:false},
        Mutant {name:"pure_read_inserted",module:"Core",from:"⟨execute cf ef e, [], 0⟩",to:"⟨execute cf ef e, [0], 1⟩",theorem:"pure_has_no_observations",counterexample:"Even a constant pure expression now reports one read and price 1.",append_semantics:false},
        Mutant {name:"context_unbound",module:"Boundary",from:"decide (actual = expected ∧ reading.context = expected ∧",to:"decide (reading.context = expected ∧",theorem:"evidence_binding",counterexample:"An altered request/source/input context is accepted while all remaining fields and ledger match.",append_semantics:false},
        Mutant {name:"ledger_unbound",module:"Boundary",from:"reading.offer ∈ expected.publicRequest.offers ∧ reading ∈ ledger)",to:"reading.offer ∈ expected.publicRequest.offers)",theorem:"evidence_binding",counterexample:"An empty issued ledger cannot justify an accepted reading.",append_semantics:false},
        Mutant {name:"version_reset",module:"Boundary",from:".ok ⟨board, offers, budget⟩",to:".ok ⟨{board with version := ⟨0, by decide⟩}, offers, budget⟩",theorem:"preparation_preserves",counterexample:"Board version 1 must remain version 1.",append_semantics:false},
        Mutant {name:"offer_subset_dropped",module:"Boundary",from:".ok ⟨board, offers, budget⟩",to:".ok ⟨board, [], budget⟩",theorem:"preparation_preserves",counterexample:"One valid passed offer must not become an empty request.",append_semantics:false},
        Mutant {name:"addition_operand_dropped",module:"Core",from:"=> checkedNat (a.val + b.val)",to:"=> checkedNat a.val",theorem:"add_value",counterexample:"1 + 2 must be 3, not 1.",append_semantics:true},
    ];
    mutations
        .iter()
        .map(|m| {
            let start = Instant::now();
            let source = read(root, &format!("{LEAN}/AutoPFinite/{}.lean", m.module));
            assert_eq!(
                source.matches(m.from).count(),
                1,
                "mutation anchor {}",
                m.name
            );
            let mut changed = source.replacen(m.from, m.to, 1);
            if m.append_semantics {
                changed.push('\n');
                changed.push_str(
                    &read(root, &format!("{LEAN}/AutoPFinite/Semantics.lean")).replacen(
                        "import AutoPFinite.Core\n",
                        "",
                        1,
                    ),
                );
            }
            let target = format!("theorem {}", m.theorem);
            let lines: Vec<_> = changed.lines().collect();
            let first = lines.iter().position(|l| l.contains(&target)).unwrap();
            let last = lines
                .iter()
                .enumerate()
                .skip(first + 1)
                .find(|(_, l)| {
                    ["theorem ", "def ", "inductive ", "structure ", "end "]
                        .iter()
                        .any(|s| l.starts_with(s))
                })
                .map_or(lines.len(), |(i, _)| i);
            let file_name = format!("Mutant_{}.lean", m.name);
            let file = dir.join(&file_name);
            fs::write(&file, &changed).unwrap();
            let (success, diagnostic) = lean(root, &file);
            fs::write(dir.join(format!("{}.log", m.name)), &diagnostic).unwrap();
            assert!(!success, "semantic mutant survived: {}", m.name);
            assert!(
                !diagnostic.contains("Unknown identifier")
                    && !diagnostic.contains("unknown module prefix")
                    && !diagnostic.contains("unexpected token"),
                "invalid mutation {}: {diagnostic}",
                m.name
            );
            assert!(
                diagnostic
                    .lines()
                    .filter(|l| l.contains(": error:"))
                    .any(|l| {
                        l.split(&format!("{file_name}:"))
                            .nth(1)
                            .and_then(|s| s.split(':').next())
                            .and_then(|s| s.parse::<usize>().ok())
                            .is_some_and(|n| n > first && n <= last)
                    }),
                "no failure in target theorem {}: {diagnostic}",
                m.theorem
            );
            json!({"name":m.name,"target":m.theorem,"counterexample":m.counterexample,
            "status":"rejected_at_target_theorem","elapsed_ms":start.elapsed().as_millis(),
            "mutant_lf_sha256":digest(changed.as_bytes()),"diagnostic_bytes":diagnostic.len()})
        })
        .collect()
}

pub fn run(root: &Path, dir: &Path) -> Value {
    let start = Instant::now();
    let mut names = vec![];
    for module in MODULES {
        let text = read(root, &format!("{LEAN}/AutoPFinite/{module}.lean"));
        for line in text.lines() {
            let s = line.trim();
            assert!(
                !s.starts_with("axiom ") && !s.starts_with("unsafe ") && !s.starts_with("partial "),
                "unapproved declaration"
            );
            assert!(
                !s.split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(|t| t == "sorry"),
                "proof placeholder"
            );
        }
        names.extend(theorem_names(
            &text,
            if *module == "Boundary" {
                "AutoPFinite.Boundary"
            } else {
                "AutoPFinite"
            },
        ));
    }
    let audit = dir.join("Audit.lean");
    let mut text =
        "import AutoPFiniteCore\nimport AutoPFiniteCensus\nset_option pp.fullNames true\nset_option pp.universes true\n"
            .to_owned();
    let transport = vec!["AutoPFinite.Wire.line".to_owned()];
    for name in names.iter().chain(&transport) {
        text.push_str(&format!("#eval IO.println \"BEGIN:{name}\"\n#check @{name}\n#print axioms {name}\n#eval IO.println \"END:{name}\"\n"));
    }
    fs::write(&audit, text).unwrap();
    let (ok, output) = lean(root, &audit);
    fs::write(dir.join("theorems.log"), &output).unwrap();
    assert!(ok, "{output}");
    let output = output.replace("\r\n", "\n");
    let statements = parse_audit(&output, &names, &["propext", "Quot.sound"]);
    let transport = parse_audit(
        &output,
        &transport,
        &["propext", "Quot.sound", "Classical.choice"],
    );
    let version = Command::new("lake")
        .args(["env", "lean", "--version"])
        .current_dir(root)
        .output()
        .unwrap();
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap();
    assert!(version.contains("version 4.33.0"));
    let mut hashes = BTreeMap::new();
    source_closure(root, &format!("{LEAN}/AutoPFiniteCensus.lean"), &mut hashes);
    for file in [
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "code/rust/Cargo.toml",
        "code/rust/Cargo.lock",
        "anomalon/omega_engine/operations/operations/cicd/gates.toml",
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s2/Cargo.toml",
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s1/Cargo.toml",
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s2/contract.json",
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s1/contract.json",
        "dag/derivations/integration/omega_products_2026-11-13/s3/coverage.json",
    ] {
        hashes.insert(file.to_owned(), digest(read(root, file).as_bytes()));
    }
    for dir in [
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s2",
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s2/tests",
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s2/examples",
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s1",
        "atlas/ANA-005-SMPLX/000_simplex_autop/code/autop_s1/tests",
    ] {
        hash_rust_tree(root, &root.join(dir), &mut hashes);
    }
    let receipt = json!({"schema":"omega.autop.s3.lean.v1","lean_version":"4.33.0",
        "allowed_axioms":["propext","Quot.sound"],"source_hashes_lf_sha256":hashes,"theorems":statements,
        "transport_outside_proof_library":transport});
    fs::write(
        dir.join("lean_receipt.json"),
        serde_json::to_string_pretty(&receipt).unwrap() + "\n",
    )
    .unwrap();
    if std::env::var("OMEGA_S4_REVIEW_RECORD_RECEIPTS").as_deref() == Ok("1") {
        fs::create_dir_all(root.join(RECEIPT).parent().unwrap()).unwrap();
        fs::write(
            root.join(RECEIPT),
            serde_json::to_string_pretty(&receipt).unwrap() + "\n",
        )
        .unwrap();
    } else {
        let saved: Value = serde_json::from_str(&read(root, RECEIPT)).unwrap();
        assert_eq!(
            receipt, saved,
            "S3 receipt differs from current sources/theorems/axioms"
        );
    }
    let mutations = mutation_audit(root, dir);
    let result = json!({"theorems":names.len(),"source_files":hashes.len(),"allowed_axioms":["propext","Quot.sound"],
        "transport_outside_proof_library":transport,
        "semantic_definition_mutations":mutations,"audit_elapsed_ms":start.elapsed().as_millis(),
        "lean_version_output":version.trim(),"receipt_bytes":fs::metadata(dir.join("lean_receipt.json")).unwrap().len(),
        "status":"passed"});
    fs::write(
        dir.join("proof_audit.json"),
        serde_json::to_string_pretty(&result).unwrap() + "\n",
    )
    .unwrap();
    result
}
