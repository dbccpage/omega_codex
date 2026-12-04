//! The Gleason Lean audit keeps Unicode identifiers, follows scopes, and fails closed.
//!
//! The first 20 tests port the 20 test functions of the Python suite of the audit it replaces
//! (`scripts/test_gleason_lean_audit.py`, deleted). The rest are new: the expectation file, the
//! command line and its exit codes, parity cases whose expected text was recorded from the
//! Python audit (Python 3.13), and the checks this port adds on purpose. The historical byte comparison is selected explicitly with --ignored.

use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command as Proc;
use std::sync::atomic::{AtomicUsize, Ordering};
use tfqm_gleason_checks::lean_audit::*;

const MODULE_SOURCE: [(&str, &str); 9] = [
    ("BornGaussianParallelogramRigidity", "namespace BornFinite.GaussianTomography\n\n  theorem alg_one : True := trivial\n\nend BornFinite.GaussianTomography\n"),
    (
        "GleasonRealSphere",
        "namespace GleasonReal\n/-- doc with a fake `theorem not_here` and\n  /- nested `lemma also_not_here : True := trivial` -/\ninside -/\nlemma real_one : True := trivial\n-- theorem commented_out : False := sorry\nend GleasonReal\n",
    ),
    (
        "GleasonComplexSphere",
        "  namespace GleasonComplex\n  structure Frame where\n    x : Nat\n  @[simp] lemma simp_one : True := trivial\n  @[ext]\n  protected theorem ext_two : True := trivial\n  end GleasonComplex\n",
    ),
    (
        "GleasonGaussianBridge",
        concat!(
            "namespace BornFinite.GleasonBridge\n",
            "noncomputable def f₀ (x : Nat) : Nat := x\n",
            "def ι (x : Nat) : Nat := x\n",
            "lemma nonZero_of_ι_ne_zero : True := trivial\n",
            "theorem F_ι : True := trivial\n",
            "def C₁ : Nat := 1\n",
            "  section Helpers\n",
            "    lemma inner_helper : True := trivial\n",
            "    section Deep\n",
            "      lemma deep_helper : True := trivial\n",
            "    end Deep\n",
            "    lemma after_deep : True := trivial\n",
            "  end Helpers\n",
            "lemma after_helpers : True := trivial\n",
            "private @[simp] lemma hidden : True := trivial\n",
            "instance : Inhabited Nat := ⟨0⟩\n",
            "instance (n : Nat) : Nonempty Nat := ⟨n⟩\n",
            "scoped instance named_inst : Nonempty Bool := ⟨true⟩\n",
            "theorem born_of_uniformlyRayContinuous : True := trivial\n",
            "lemma zero_sub' : True := trivial\n",
            "end BornFinite.GleasonBridge\n",
        ),
    ),
    (
        "GleasonBornCompletion",
        "namespace BornFinite.BornCompletion\n  noncomputable section\n    def Qc (x : Nat) : Nat := x\n    theorem isUniformlyRayContinuous_quadRay : True := trivial\n  end\n  theorem after_noncomputable_section : True := trivial\nend BornFinite.BornCompletion\n",
    ),
    ("BornGaussianFiniteModel", "namespace BornFinite.GaussianFiniteModel\n  theorem finite_model_one : True := trivial\nend BornFinite.GaussianFiniteModel\n"),
    ("GleasonContinuumShadow", "namespace BornFinite.ContinuumShadow\n  theorem shadow_one : True := trivial\nend BornFinite.ContinuumShadow\n"),
    ("GleasonContinuumDevelopment", "namespace BornFinite.ContinuumDevelopment\n  theorem dev_one : True := trivial\nend BornFinite.ContinuumDevelopment\n"),
    ("ContinuumDerivationSpine", "namespace BornFinite.ContinuumDerivationSpine\n  theorem spine_one : True := trivial\nend BornFinite.ContinuumDerivationSpine\n"),
];

/// Independent ground truth for MODULE_SOURCE, never computed by the audit.
fn expected_declarations() -> Vec<(&'static str, Vec<&'static str>)> {
    vec![
        ("BornGaussianParallelogramRigidity", vec!["BornFinite.GaussianTomography.alg_one"]),
        ("GleasonRealSphere", vec!["GleasonReal.real_one"]),
        ("GleasonComplexSphere", vec!["GleasonComplex.Frame", "GleasonComplex.simp_one", "GleasonComplex.ext_two"]),
        (
            "GleasonGaussianBridge",
            vec![
                "BornFinite.GleasonBridge.f₀",
                "BornFinite.GleasonBridge.ι",
                "BornFinite.GleasonBridge.nonZero_of_ι_ne_zero",
                "BornFinite.GleasonBridge.F_ι",
                "BornFinite.GleasonBridge.C₁",
                "BornFinite.GleasonBridge.inner_helper",
                "BornFinite.GleasonBridge.deep_helper",
                "BornFinite.GleasonBridge.after_deep",
                "BornFinite.GleasonBridge.after_helpers",
                "BornFinite.GleasonBridge.named_inst",
                "BornFinite.GleasonBridge.born_of_uniformlyRayContinuous",
                "BornFinite.GleasonBridge.zero_sub'",
            ],
        ),
        (
            "GleasonBornCompletion",
            vec![
                "BornFinite.BornCompletion.Qc",
                "BornFinite.BornCompletion.isUniformlyRayContinuous_quadRay",
                "BornFinite.BornCompletion.after_noncomputable_section",
            ],
        ),
        ("BornGaussianFiniteModel", vec!["BornFinite.GaussianFiniteModel.finite_model_one"]),
        ("GleasonContinuumShadow", vec!["BornFinite.ContinuumShadow.shadow_one"]),
        ("GleasonContinuumDevelopment", vec!["BornFinite.ContinuumDevelopment.dev_one"]),
        ("ContinuumDerivationSpine", vec!["BornFinite.ContinuumDerivationSpine.spine_one"]),
    ]
}

type Decls = Vec<(String, Vec<String>)>;

fn owned(d: Vec<(&str, Vec<&str>)>) -> Decls {
    d.into_iter().map(|(m, n)| (m.to_string(), n.into_iter().map(String::from).collect())).collect()
}

fn set_module(d: &mut Decls, module: &str, names: Vec<&str>) {
    if let Some(e) = d.iter_mut().find(|(m, _)| m == module) {
        e.1 = names.into_iter().map(String::from).collect();
    }
}

static N: AtomicUsize = AtomicUsize::new(0);

fn empty_root() -> PathBuf {
    let root = std::env::temp_dir().join(format!("gleason_lean_audit_{}_{}", std::process::id(), N.fetch_add(1, Ordering::SeqCst)));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("lean4")).unwrap();
    std::fs::create_dir_all(root.join(EXPECTATION).parent().unwrap()).unwrap();
    root
}

fn make_root(sources: &[(&str, &str)]) -> PathBuf {
    let root = empty_root();
    for (name, text) in sources {
        write(&root, name, text);
    }
    for dep in DEPENDENCIES {
        write(&root, dep, &format!("-- {dep}\n"));
    }
    std::fs::write(root.join("lean4/lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
    std::fs::write(root.join("lean4/lake-manifest.json"), "{}\n").unwrap();
    std::fs::write(root.join("lean4/lakefile.lean"), "-- lakefile\n").unwrap();
    root
}

fn write(root: &Path, module: &str, text: &str) {
    std::fs::write(root.join(format!("lean4/{module}.lean")), text).unwrap();
}

fn with_source(module: &str, text: &'static str) -> Vec<(&'static str, &'static str)> {
    MODULE_SOURCE.iter().map(|(m, t)| if *m == module { (*m, text) } else { (*m, *t) }).collect()
}

fn good_output_of(decls: &Decls, compiler: bool) -> String {
    let mut lines = Vec::new();
    for (module, names) in decls {
        for n in names {
            lines.push(format!("'{n}' depends on axioms: [propext, Classical.choice,\n Quot.sound]"));
        }
        if compiler {
            lines.extend(names.iter().map(|n| format!("COMPILER_DECL:{module}:{n}")));
        }
    }
    lines.join("\n") + "\n"
}

fn good_output() -> String {
    good_output_of(&owned(expected_declarations()), true)
}

fn expectation_of(root: &Path, decls: &Decls) -> Value {
    let pins: serde_json::Map<String, Value> = pins(root).unwrap().into_iter().map(|(p, d)| (p, Value::String(d))).collect();
    let d: serde_json::Map<String, Value> = decls.iter().map(|(m, n)| (m.clone(), json!(n))).collect();
    json!({"schema_version": SCHEMA, "modules": MODULES, "dependencies": DEPENDENCIES, "allowed_axioms": ALLOWED_AXIOMS, "pins": pins, "declarations": d})
}

fn expectation(root: &Path) -> Value {
    expectation_of(root, &owned(expected_declarations()))
}

fn has(errors: &[String], e: &str) -> bool {
    errors.iter().any(|x| x == e)
}

#[test]
fn review_reproducer_indented_theorem_is_discovered_and_enforced() {
    let reproducer = "namespace ReviewExample\n  theorem indented : True := trivial\nend ReviewExample\n";
    assert_eq!(inventory_of(reproducer).unwrap(), vec!["ReviewExample.indented"]);
    let root = make_root(&with_source("GleasonRealSphere", reproducer));
    let mut decls = owned(expected_declarations());
    set_module(&mut decls, "GleasonRealSphere", vec!["ReviewExample.indented"]);
    let exp = expectation_of(&root, &decls);
    let mut omitted = decls.clone();
    set_module(&mut omitted, "GleasonRealSphere", vec![]);
    let out = good_output_of(&omitted, true);
    assert!(has(&verify(&root, &out, &exp).unwrap(), "missing report: ReviewExample.indented"));
    let forged = verify(&root, &out, &expectation_of(&root, &omitted)).unwrap();
    assert!(has(&forged, "empty expected declaration inventory: GleasonRealSphere"));
    assert!(forged.iter().any(|e| e.starts_with("declaration inventory differs")));
}

#[test]
fn inventory_keeps_unicode_identifiers_and_scopes() {
    let root = make_root(&MODULE_SOURCE);
    assert_eq!(inventory(&root).unwrap(), owned(expected_declarations()));
}

#[test]
fn attributes_modifiers_and_nested_scopes_variants() {
    let src = concat!(
        "namespace Outer\n",
        "  namespace Inner.Sub\n",
        "    @[simp, norm_cast]\n",
        "    noncomputable @[ext] protected def d₁' : Nat := 1\n",
        "    section\n",
        "      local instance inst_local : Inhabited Nat := ⟨0⟩\n",
        "      class inductive ClsProp : Prop where\n",
        "    end\n",
        "    abbrev abb_after_anon : Nat := 2\n",
        "  end Sub\n",
        "  theorem after_sub : True := trivial\n",
        "end Outer.Inner\n",
    );
    assert_eq!(
        inventory_of(src).unwrap(),
        vec!["Outer.Inner.Sub.d₁'", "Outer.Inner.Sub.inst_local", "Outer.Inner.Sub.ClsProp", "Outer.Inner.Sub.abb_after_anon", "Outer.Inner.after_sub"]
    );
}

#[test]
fn unsupported_or_malformed_syntax_fails_visibly() {
    for bad in [
        "namespace OpenOnly\ntheorem a : True := trivial\n",
        "namespace A\nsection\ntheorem a : True := trivial\nend A\n",
        "namespace A\ntheorem a : True := trivial\nend\n",
        "namespace A\nsection B\ntheorem a : True := trivial\nend C\nend A\n",
        "namespace A\ntheorem a : True := trivial\nend A\nend A\n",
        "namespace A\ntheorem\n  split_name : True := trivial\nend A\n",
        "namespace A\ntheorem a : True := trivial theorem b : True := trivial\nend A\n",
        "namespace A\ntheorem a : True := trivial\nend A\n@[simp]\n",
        "namespace A\n@[simp lemma a : True := trivial\nend A\n",
        "namespace A\ntheorem a : True := trivial\n/- unclosed comment\nend A\n",
    ] {
        assert!(inventory_of(bad).is_err(), "accepted: {bad:?}");
    }
}

#[test]
fn empty_module_inventory_fails() {
    let root = make_root(&with_source("GleasonRealSphere", "-- only comments, no declarations\n"));
    assert!(inventory(&root).unwrap_err().0.contains("empty declaration inventory"));
    let errors = verify(&root, &good_output(), &expectation(&root)).unwrap();
    assert!(errors.iter().any(|e| e.contains("empty declaration inventory")));
}

#[test]
fn duplicate_names_are_an_error() {
    let root = make_root(&with_source(
        "GleasonRealSphere",
        "namespace GleasonReal\nlemma a : True := trivial\nlemma a : True := trivial\nend GleasonReal\n",
    ));
    assert!(inventory(&root).is_err());
}

#[test]
fn good_output_passes() {
    let root = make_root(&MODULE_SOURCE);
    assert_eq!(verify(&root, &good_output(), &expectation(&root)).unwrap(), Vec::<String>::new());
}

#[test]
fn missing_report_fails() {
    let root = make_root(&MODULE_SOURCE);
    let out = good_output().replace("'BornFinite.GleasonBridge.F_ι' depends on axioms: [propext, Classical.choice,\n Quot.sound]\n", "");
    assert!(has(&verify(&root, &out, &expectation(&root)).unwrap(), "missing report: BornFinite.GleasonBridge.F_ι"));
}

#[test]
fn contradictory_and_identical_duplicate_reports_fail() {
    let root = make_root(&MODULE_SOURCE);
    let exp = expectation(&root);
    let out = format!("'GleasonReal.real_one' depends on axioms: [propext, sorryAx]\n{}", good_output());
    let errors = verify(&root, &out, &exp).unwrap();
    assert!(has(&errors, "contradictory duplicate reports for GleasonReal.real_one"));
    assert!(has(&errors, "unexpected axioms for GleasonReal.real_one: ['sorryAx']"));
    let out = format!("'GleasonReal.real_one' depends on axioms: [propext, Classical.choice, Quot.sound]\n{}", good_output());
    assert!(has(&verify(&root, &out, &exp).unwrap(), "duplicate report for GleasonReal.real_one"));
}

#[test]
fn unexpected_extra_report_fails() {
    let root = make_root(&MODULE_SOURCE);
    let out = good_output() + "'GleasonReal.unrecorded' does not depend on any axioms\n";
    assert!(has(&verify(&root, &out, &expectation(&root)).unwrap(), "unexpected report: GleasonReal.unrecorded"));
}

#[test]
fn stale_source_fails() {
    let root = make_root(&MODULE_SOURCE);
    let exp = expectation(&root);
    write(&root, "BornGaussianTomographyReduction", "-- BornGaussianTomographyReduction\n-- edited\n");
    assert!(has(&verify(&root, &good_output(), &exp).unwrap(), "stale source pin: fm/lean/BornGaussianTomographyReduction.lean"));
}

#[test]
fn changed_inventory_fails() {
    let root = make_root(&MODULE_SOURCE);
    let exp = expectation(&root);
    write(&root, "GleasonRealSphere", "namespace GleasonReal\nlemma real_one : True := trivial\nlemma real_two : True := trivial\nend GleasonReal\n");
    let errors = verify(&root, &good_output(), &exp).unwrap();
    assert!(errors.iter().any(|e| e.starts_with("declaration inventory differs")));
    assert!(has(&errors, "stale source pin: lean4/GleasonRealSphere.lean"));
}

#[test]
fn unexpected_axiom_fails() {
    let root = make_root(&MODULE_SOURCE);
    let out = good_output().replace(
        "'GleasonReal.real_one' depends on axioms: [propext, Classical.choice,\n Quot.sound]",
        "'GleasonReal.real_one' depends on axioms: [propext, sorryAx]",
    );
    assert!(has(&verify(&root, &out, &expectation(&root)).unwrap(), "unexpected axioms for GleasonReal.real_one: ['sorryAx']"));
}

#[test]
fn error_line_and_forbidden_token_in_module_or_dependency_fail() {
    let root = make_root(&with_source("GleasonComplexSphere", "namespace GleasonComplex\nlemma bad : False := sorry\nend GleasonComplex\n"));
    write(&root, "BornGaussRat", "import UnpinnedLocalModule\n-- dependency with native_decide\ndef d : Bool := by native_decide\n");
    let inv = inventory(&root).unwrap();
    let exp = expectation_of(&root, &inv);
    let out = good_output_of(&inv, true) + "GleasonAudit.lean:3:0: error: unknown constant\n";
    let errors = verify(&root, &out, &exp).unwrap();
    assert!(has(&errors, "forbidden token: GleasonComplexSphere: sorry"));
    assert!(has(&errors, "forbidden token: BornGaussRat: native_decide"));
    assert!(has(&errors, "unpinned import: BornGaussRat: UnpinnedLocalModule"));
    assert!(has(&errors, "Lean output contains an error line"));
}

#[test]
fn incomplete_expectation_declarations_fail() {
    let root = make_root(&MODULE_SOURCE);
    let mut exp = expectation(&root);
    exp["declarations"].as_object_mut().unwrap().remove("GleasonBornCompletion");
    assert!(has(&verify(&root, &good_output(), &exp).unwrap(), "expectation declarations missing required modules"));
}

#[test]
fn compiler_declaration_mismatch_in_output_fails() {
    let root = make_root(&MODULE_SOURCE);
    let out = good_output() + "COMPILER_DECL:GleasonRealSphere:GleasonReal.indented_extra\n";
    assert!(has(&verify(&root, &out, &expectation(&root)).unwrap(), "compiler declaration inventory differs for GleasonRealSphere"));
}

#[test]
fn missing_or_duplicate_compiler_declarations_fail() {
    let root = make_root(&MODULE_SOURCE);
    let exp = expectation(&root);
    let errors = verify(&root, &good_output_of(&owned(expected_declarations()), false), &exp).unwrap();
    for module in MODULES {
        assert!(has(&errors, &format!("compiler declaration inventory differs for {module}")));
    }
    let out = good_output() + "COMPILER_DECL:GleasonRealSphere:GleasonReal.real_one\nCOMPILER_DECL:UnexpectedMod:Foo.bar\n";
    let errors = verify(&root, &out, &exp).unwrap();
    assert!(has(&errors, "duplicate compiler declaration in GleasonRealSphere"));
    assert!(has(&errors, "unexpected compiler declaration module: UnexpectedMod"));
}

#[test]
fn dangling_attribute_before_section_or_mutual_and_nonstandard_imports_fail() {
    for kw in ["section S\nend S\n", "noncomputable section\nend\n", "mutual\nend\n"] {
        assert!(inventory_of(&format!("@[simp]\n{kw}")).unwrap_err().0.contains("dangling attribute"));
    }
    let root = make_root(&MODULE_SOURCE);
    write(&root, "BornGaussRat", "import all UnpinnedModule\n-- sorryAx check\n");
    let real = MODULE_SOURCE[1].1.to_string() + "\n-- reference to sorryAx outside comment:\n-- wait\n";
    write(&root, "GleasonRealSphere", &real);
    let errors = verify(&root, &good_output(), &expectation(&root)).unwrap();
    assert!(has(&errors, "unpinned import: BornGaussRat: import all UnpinnedModule"));
}

#[test]
fn emit_includes_compiler_environment_check() {
    let root = make_root(&MODULE_SOURCE);
    let target = root.join("lean4/.audit/GleasonAudit.lean");
    let (line, ok) = run(&root, &Command::Emit { target: target.to_str().unwrap().into() }).unwrap();
    assert!(ok);
    let count: usize = expected_declarations().iter().map(|(_, n)| n.len()).sum();
    assert!(line.ends_with(&format!("\"declarations\": {count}}}\n")));
    let emitted = std::fs::read_to_string(&target).unwrap();
    assert!(emitted.contains("import Lean"));
    assert!(emitted.contains("COMPILER_DECL:"));
    assert!(emitted.contains("#print axioms BornFinite.BornCompletion.after_noncomputable_section"));
}

fn verify_cmd(out: &Path) -> Command {
    Command::Verify { lean_output: out.to_str().unwrap().into(), expectation: EXPECTATION.into() }
}

fn update_cmd(out: &Path) -> Command {
    Command::Update { lean_output: out.to_str().unwrap().into(), expectation: EXPECTATION.into() }
}

#[test]
fn update_then_verify_round_trip() {
    let root = make_root(&MODULE_SOURCE);
    let out_path = root.join("audit.txt");
    std::fs::write(&out_path, good_output()).unwrap();
    assert!(run(&root, &update_cmd(&out_path)).unwrap().1);
    let written: Value = serde_json::from_str(&std::fs::read_to_string(root.join(EXPECTATION)).unwrap()).unwrap();
    assert_eq!(written["schema_version"], SCHEMA);
    let decls: serde_json::Map<String, Value> = expected_declarations().into_iter().map(|(m, n)| (m.to_string(), json!(n))).collect();
    assert_eq!(written["declarations"], Value::Object(decls));
    let bridge = std::fs::read(root.join("fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean")).unwrap();
    let digest: String = Sha256::digest(&bridge).iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(written["pins"]["fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean"], digest.as_str());
    let (_, ok) = run(&root, &verify_cmd(&out_path)).unwrap();
    assert!(ok);
    // a missing expectation file is itself a failure, never a silent pass
    std::fs::remove_file(root.join(EXPECTATION)).unwrap();
    let (text, ok) = run(&root, &verify_cmd(&out_path)).unwrap();
    assert!(!ok && text.contains("missing expectation file"));
}

#[test]
fn a_failing_output_is_refused_by_update() {
    let root = make_root(&MODULE_SOURCE);
    let out_path = root.join("audit.txt");
    std::fs::write(&out_path, good_output() + "x.lean:1:0: error: boom\n").unwrap();
    let (text, ok) = run(&root, &update_cmd(&out_path)).unwrap();
    assert!(!ok && text.contains("Lean output contains an error line"));
    assert!(!root.join(EXPECTATION).exists());
}

/// The committed expectation file is in the form `update` writes: the same fields in the same
/// order, the same note and lists, and the writer's layout, byte for byte.
#[test]
fn committed_expectation_is_in_the_update_format() {
    // The fields that come from the pinned files (pins, declarations, lean_toolchain) are taken
    // from the committed file, so an edit to a pinned file does not fail this test; `verify`
    // reports a stale pin, and `committed_expectation_pins_the_current_sources` checks them.
    fn ordered(v: &Value) -> tfqm_gleason_checks::json::Json {
        use tfqm_gleason_checks::json::Json;
        match v {
            Value::String(s) => Json::Str(s.clone()),
            Value::Array(items) => Json::Arr(items.iter().map(ordered).collect()),
            Value::Object(m) => Json::Obj(m.iter().map(|(k, x)| (k.clone(), ordered(x))).collect()),
            other => panic!("unexpected value in a source-derived field: {other}"),
        }
    }
    let root = tfqm_gleason_checks::receipt::find_repo_root(Path::new(env!("CARGO_MANIFEST_DIR"))).unwrap();
    let want = std::fs::read_to_string(root.join(EXPECTATION)).unwrap();
    let committed: Value = serde_json::from_str(&want).unwrap();
    let tfqm_gleason_checks::json::Json::Obj(mut fields) = tfqm_gleason_checks::lean_audit::expectation(&root).unwrap() else { panic!("expectation is not an object") };
    for (key, value) in &mut fields {
        if ["pins", "declarations", "lean_toolchain"].contains(&key.as_str()) {
            *value = ordered(&committed[key.as_str()]);
        }
    }
    assert_eq!(tfqm_gleason_checks::json::Json::Obj(fields).dump_unicode(), want);
}

/// Reconstruct the TFQM project layout that produced the historical expectation.
#[test]
#[ignore = "historical TFQM source and project byte comparison"]
fn committed_expectation_pins_the_current_sources() {
    let root = tfqm_gleason_checks::receipt::find_repo_root(Path::new(env!("CARGO_MANIFEST_DIR"))).unwrap();
    let want = std::fs::read_to_string(root.join(EXPECTATION)).unwrap();
    let replay = empty_root();
    for module in MODULES.into_iter().chain(DEPENDENCIES) {
        let rel = format!("lean4/{module}.lean");
        std::fs::copy(codex_check_common::recorded_path(&root, &rel), replay.join(rel)).unwrap();
    }
    for name in ["lean-toolchain", "lake-manifest.json", "lakefile.lean"] {
        let archived = if name == "lakefile.lean" { ARCHIVE_OWNER.to_owned() } else { format!("{TFQM_ARCHIVE}/{name}") };
        std::fs::copy(root.join(archived), replay.join("lean4").join(name)).unwrap();
    }
    assert_eq!(tfqm_gleason_checks::lean_audit::expectation(&replay).unwrap().dump_unicode(), want);
}

#[test]
fn omega_audit_detects_active_project_drift_with_an_archive_present() {
    let root = make_root(&MODULE_SOURCE);
    let archived = root.join("dag/derivations/integration/tfqm/gleason_build_inputs");
    std::fs::create_dir_all(&archived).unwrap();
    for (original, active) in [("lean-toolchain", "lean-toolchain"), ("lake-manifest.json", "lake-manifest.json"), ("lakefile.lean", "lakefile.toml")] {
        let nested = root.join("lean4").join(original);
        std::fs::copy(&nested, archived.join(original)).unwrap();
        std::fs::rename(nested, root.join(active)).unwrap();
    }
    let expected = expectation(&root);
    assert!(expected["pins"]["lakefile.toml"].is_string());
    std::fs::write(root.join("lakefile.toml"), "name = \"changed\"\n").unwrap();
    assert!(has(&verify(&root, &good_output(), &expected).unwrap(), "stale source pin: lakefile.toml"));
}

const TFQM_ARCHIVE: &str = "dag/derivations/integration/tfqm/gleason_build_inputs";
const ARCHIVE_OWNER: &str = "fm/lean/Archive/Tfqm/Integration/GleasonBuildInputs/lakefile.lean";
const LAYOUT_HEADER: &str = "previous_path\tcurrent_path\tprevious_git_blob\tkind\n";

fn import_tfqm_project(root: &Path) -> String {
    let archive = root.join(TFQM_ARCHIVE);
    std::fs::create_dir_all(&archive).unwrap();
    for (key, active) in [("lean-toolchain", "lean-toolchain"), ("lake-manifest.json", "lake-manifest.json"), ("lakefile.lean", "lakefile.toml")] {
        std::fs::rename(root.join("lean4").join(key), archive.join(key)).unwrap();
        std::fs::write(root.join(active), "different active project").unwrap();
    }
    let current = root.join(ARCHIVE_OWNER);
    std::fs::create_dir_all(current.parent().unwrap()).unwrap();
    std::fs::rename(archive.join("lakefile.lean"), current).unwrap();
    let row = format!("{TFQM_ARCHIVE}/lakefile.lean\t{ARCHIVE_OWNER}\td07e4545bc07e8b3394c03204a2b0e07485ff4e6\tlean-source\n");
    std::fs::write(root.join("dag/derivation_layout.tsv"), format!("{LAYOUT_HEADER}{row}")).unwrap();
    row
}

#[test]
fn archived_transcript_uses_one_project_and_the_historical_pin_keys() {
    let root = make_root(&MODULE_SOURCE);
    let historical = expectation(&root);
    import_tfqm_project(&root);
    assert!(verify(&root, &good_output(), &historical).unwrap().is_empty());
    std::fs::write(root.join(ARCHIVE_OWNER), "edited archival input").unwrap();
    assert!(has(&verify(&root, &good_output(), &historical).unwrap(), "stale source pin: lean4/lakefile.lean"));
    std::fs::remove_file(root.join(TFQM_ARCHIVE).join("lean-toolchain")).unwrap();
    assert!(verify(&root, &good_output(), &historical).unwrap_err().0.contains("cannot read archived lean4/lean-toolchain"));
}

#[test]
fn old_copies_cannot_mask_a_changed_or_missing_registered_lakefile() {
    let root = make_root(&MODULE_SOURCE);
    let historical = expectation(&root);
    let row = import_tfqm_project(&root);
    let current = root.join(ARCHIVE_OWNER);
    let old = root.join(TFQM_ARCHIVE).join("lakefile.lean");
    let nested = root.join("lean4/lakefile.lean");
    std::fs::copy(&current, &old).unwrap();
    std::fs::copy(&current, &nested).unwrap();
    let check = || verify(&root, &good_output(), &historical);
    assert!(check().unwrap().is_empty());
    std::fs::write(&current, "changed canonical bytes").unwrap();
    assert!(check().unwrap_err().0.contains("conflicting archived project bytes"));
    std::fs::remove_file(&current).unwrap();
    assert!(check().unwrap_err().0.contains("cannot read archived lean4/lakefile.lean"));
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&old, &current).unwrap();
        assert!(check().unwrap_err().0.contains("expected a regular file"));
        std::fs::remove_file(&current).unwrap();
    }
    std::fs::copy(&old, &current).unwrap();
    std::fs::write(&nested, "changed nested bytes").unwrap();
    assert!(check().unwrap_err().0.contains("conflicting archived project bytes"));
    std::fs::remove_file(nested).unwrap();
    let layout = root.join("dag/derivation_layout.tsv");
    for bad in [format!("{row}{row}"), row.replace(ARCHIVE_OWNER, "other/lakefile.lean")] {
        std::fs::write(&layout, format!("{LAYOUT_HEADER}{bad}")).unwrap();
        assert!(check().unwrap_err().0.contains("ambiguous or invalid"));
    }
    std::fs::write(&layout, LAYOUT_HEADER).unwrap();
    assert!(check().unwrap_err().0.contains("missing"));
    std::fs::remove_file(&layout).unwrap();
    assert!(check().unwrap_err().0.contains("missing"));
}

#[test]
fn imported_transcript_cannot_overwrite_its_producers_receipt() {
    let root = make_root(&MODULE_SOURCE);
    let existing = serde_json::to_vec_pretty(&expectation(&root)).unwrap();
    std::fs::write(root.join(EXPECTATION), &existing).unwrap();
    let output = root.join("audit.txt");
    std::fs::write(&output, good_output()).unwrap();
    import_tfqm_project(&root);
    assert!(run(&root, &verify_cmd(&output)).unwrap().1);
    assert!(run(&root, &update_cmd(&output)).unwrap_err().0.contains("TFQM producer checkout"));
    std::fs::copy(root.join(ARCHIVE_OWNER), root.join("lean4/lakefile.lean")).unwrap();
    assert!(run(&root, &update_cmd(&output)).unwrap_err().0.contains("TFQM producer checkout"));
    assert_eq!(std::fs::read(root.join(EXPECTATION)).unwrap(), existing);
}

#[test]
fn independent_top_level_project_can_update_its_verified_output() {
    let root = make_root(&MODULE_SOURCE);
    for (old, new) in [("lean-toolchain", "lean-toolchain"), ("lake-manifest.json", "lake-manifest.json"), ("lakefile.lean", "lakefile.toml")] {
        std::fs::rename(root.join("lean4").join(old), root.join(new)).unwrap();
    }
    let output = root.join("audit.txt");
    std::fs::write(&output, good_output()).unwrap();
    assert!(run(&root, &update_cmd(&output)).unwrap().1);
    assert!(run(&root, &verify_cmd(&output)).unwrap().1);
}

#[test]
fn sphere_move_keeps_logical_keys_and_verifies_current_bytes_and_imports() {
    let root = make_root(&MODULE_SOURCE);
    let historical = expectation(&root);
    let mut registry = serde_json::Map::new();
    let physical = root.join("fm/lean/Math/QuantumInfo");
    std::fs::create_dir_all(&physical).unwrap();
    for module in ["GleasonRealSphere", "GleasonComplexSphere"] {
        let key = format!("lean4/{module}.lean");
        let current = format!("fm/lean/Math/QuantumInfo/{module}.lean");
        std::fs::rename(root.join(&key), root.join(&current)).unwrap();
        registry.insert(key, json!(current));
    }
    let moves = root.join("dag/derivations/lean_receipt_relocations.json");
    assert!(pins(&root).is_err());
    std::fs::write(&moves, serde_json::to_vec(&registry).unwrap()).unwrap();
    assert_eq!(historical, expectation(&root));
    assert!(verify(&root, &good_output(), &historical).unwrap().is_empty());
    let real = physical.join("GleasonRealSphere.lean");
    let original = std::fs::read_to_string(&real).unwrap();
    let flat = root.join("fm/lean/GleasonRealSphere.lean");
    std::fs::write(&flat, &original).unwrap();
    assert!(verify(&root, &good_output(), &historical).unwrap().is_empty());
    std::fs::write(&flat, "different edition").unwrap();
    assert!(pins(&root).unwrap_err().0.contains("conflicting sphere source bytes"));
    std::fs::remove_file(flat).unwrap();
    std::fs::write(&real, format!("import UnpinnedLocalModule\n{original}")).unwrap();
    let errors = verify(&root, &good_output(), &historical).unwrap();
    assert!(has(&errors, "stale source pin: lean4/GleasonRealSphere.lean"));
    assert!(has(&errors, "unpinned import: GleasonRealSphere: UnpinnedLocalModule"));
    std::fs::write(&real, format!("{original}\n-- maintained source edition\n")).unwrap();
    let out = root.join("audit.txt");
    std::fs::write(&out, good_output()).unwrap();
    assert!(run(&root, &update_cmd(&out)).unwrap().1);
    assert!(run(&root, &verify_cmd(&out)).unwrap().1);
    let wrong = "lean4/GleasonRealSphere.lean";
    registry.insert(wrong.to_owned(), json!("fm/lean/Unrelated/GleasonRealSphere.lean"));
    std::fs::write(&moves, serde_json::to_vec(&registry).unwrap()).unwrap();
    assert!(pins(&root).unwrap_err().0.contains("unexpected sphere relocation"));
    let duplicate = r#"{"lean4/GleasonRealSphere.lean":"wrong","lean4/GleasonRealSphere.lean":"fm/lean/Math/QuantumInfo/GleasonRealSphere.lean"}"#;
    std::fs::write(moves, duplicate).unwrap();
    assert!(pins(&root).unwrap_err().0.contains("duplicate field"));
}

fn move_continuum_sources(root: &Path) -> PathBuf {
    let directory = "fm/lean/sciences/physics/quantum";
    let target = root.join(directory);
    std::fs::create_dir_all(&target).unwrap();
    let mut moves = serde_json::Map::new();
    for name in ["GleasonContinuumShadow.lean", "GleasonContinuumDevelopment.lean"] {
        let key = format!("lean4/{name}");
        let current = format!("{directory}/{name}");
        std::fs::rename(root.join(&key), root.join(&current)).unwrap();
        moves.insert(key, json!(current));
        moves.insert(format!("fm/lean/{name}"), json!(current));
    }
    std::fs::write(root.join("dag/derivations/lean_receipt_relocations.json"), serde_json::to_vec(&moves).unwrap()).unwrap();
    target
}

#[test]
fn continuum_audit_and_operational_receipts_require_the_registered_sources() {
    use tfqm_gleason_checks::{development, receipt::Receipt, shadow};
    let root = make_root(&MODULE_SOURCE);
    let historical = expectation(&root);
    let expected = Receipt::Shadow.render(&root).unwrap();
    let current = move_continuum_sources(&root);
    assert_eq!(expectation(&root), historical);
    assert!(verify(&root, &good_output(), &historical).unwrap().is_empty());
    assert_eq!(Receipt::Shadow.render(&root).unwrap(), expected);
    let reference = root.join("shadow.json");
    std::fs::write(&reference, expected).unwrap();
    let file = current.join("GleasonContinuumShadow.lean");
    let original = std::fs::read(&file).unwrap();
    std::fs::write(&file, [original.as_slice(), b"\n-- changed edition\n"].concat()).unwrap();
    assert!(Receipt::Shadow.check_against(&root, &reference).unwrap_err().0.contains("drifted"));
    let flat = root.join("fm/lean/GleasonContinuumShadow.lean");
    std::fs::write(&flat, &original).unwrap();
    assert!(shadow::verify_all(&root).unwrap_err().0.contains("conflicting continuum source bytes"));
    std::fs::write(root.join(shadow::LEAN_MODULE), original).unwrap();
    std::fs::remove_file(&file).unwrap();
    assert!(shadow::verify_all(&root).unwrap_err().0.contains("missing fm/lean/sciences/physics/quantum"));
    let development_path = current.join("GleasonContinuumDevelopment.lean");
    std::fs::write(&development_path, [0xff]).unwrap();
    assert!(development::part_f(&root).unwrap_err().0.contains("utf-8"));
    std::fs::rename(development_path, root.join(development::LEAN_MODULE)).unwrap();
    assert!(Receipt::Development.build(&root).unwrap_err().0.contains("missing fm/lean/sciences/physics/quantum"));
}

#[test]
fn historical_spine_checks_the_development_edition_that_its_output_omits() {
    use tfqm_gleason_checks::{development, receipt::{find_repo_root, Receipt}, spine};
    let root = make_root(&MODULE_SOURCE);
    let repo = find_repo_root(Path::new(env!("CARGO_MANIFEST_DIR"))).unwrap();
    for key in [development::LEAN_MODULE, spine::LEAN_MODULE] {
        std::fs::copy(codex_check_common::recorded_lean_path(&repo, key), root.join(key)).unwrap();
    }
    let producer = expectation(&root);
    let physical = move_continuum_sources(&root).join("GleasonContinuumDevelopment.lean");
    let original = std::fs::read(&physical).unwrap();
    let changed = [original.as_slice(), b"\n-- edition tested by a different producer\n"].concat();
    std::fs::write(&physical, &changed).unwrap();
    // Independent producers can use an edited source that passes the Part F checks.
    assert!(spine::five_node_synthesis(&root).is_ok());
    import_tfqm_project(&root);
    let sheet = root.join("dag/derivations/tfqm/derivations/evidence/lean_receipts/gleason_lean_audit.json");
    std::fs::create_dir_all(sheet.parent().unwrap()).unwrap();
    let check = || spine::five_node_synthesis(&root);
    assert!(check().unwrap_err().0.contains("missing producer audit"));
    let mut edited_sheet = producer.clone();
    edited_sheet["pins"][development::LEAN_MODULE] = json!(hex::encode(Sha256::digest(&changed)));
    std::fs::write(root.join(EXPECTATION), serde_json::to_vec(&edited_sheet).unwrap()).unwrap();
    std::fs::write(&sheet, serde_json::to_vec(&producer).unwrap()).unwrap();
    assert!(check().unwrap_err().0.contains("stale TFQM producer pin"));
    let stored = Receipt::Development.default_path(&repo);
    assert!(Receipt::Development.check_against(&root, &stored).unwrap_err().0.contains("drifted"));
    std::fs::write(physical, original).unwrap();
    assert!(check().is_ok());
    let mut wrong_family = producer;
    wrong_family["schema_version"] = json!("unrelated");
    std::fs::write(sheet, serde_json::to_vec(&wrong_family).unwrap()).unwrap();
    assert!(check().unwrap_err().0.contains("invalid TFQM producer audit"));
}

#[test]
fn malformed_dotted_identifiers_fail() {
    for bad in ["theorem .a : True := trivial\n", "theorem a. : True := trivial\n", "theorem a..b : True := trivial\n"] {
        assert!(inventory_of(bad).unwrap_err().0.contains("invalid declaration identifier"), "accepted: {bad:?}");
    }
    assert_eq!(inventory_of("theorem a.b : True := trivial\n").unwrap(), vec!["a.b"]);
}

/// `inventory_of` on each source, and the result the Python audit gave for it: `OK` and the
/// names as JSON, or `ERR` and the message. The first 27 are malformed inputs; the rest exercise
/// Python's character classes (subscript digits are word characters, U+001C to U+001F are
/// whitespace), its `repr` in messages, and the declarations it leaves out or keeps as written.
const PYTHON_INVENTORY: [(&str, &str); 57] = [
    ("namespace OpenOnly\ntheorem a : True := trivial\n", "ERR unclosed scope(s) at end of module: [('namespace', 'OpenOnly')]"),
    ("namespace A\nsection\ntheorem a : True := trivial\nend A\n", "ERR line 4: mismatched 'end A': expected None, got 'A'"),
    ("namespace A\ntheorem a : True := trivial\nend\n", "ERR line 3: anonymous 'end' cannot close named namespace 'A'"),
    ("namespace A\nsection B\ntheorem a : True := trivial\nend C\nend A\n", "ERR line 4: mismatched 'end C': expected 'B', got 'C'"),
    ("namespace A\ntheorem a : True := trivial\nend A\nend A\n", "ERR line 4: mismatched 'end A': expected None, got 'A'"),
    ("namespace A\ntheorem\n  split_name : True := trivial\nend A\n", "ERR line 2: incomplete theorem declaration: 'theorem'"),
    ("namespace A\ntheorem a : True := trivial theorem b : True := trivial\nend A\n", "ERR line 2: multiple or unsupported commands on one line: 'theorem a : True := trivial theorem b : True := trivial'"),
    ("namespace A\ntheorem a : True := trivial\nend A\n@[simp]\n", "ERR dangling attributes or modifiers at end of module"),
    ("namespace A\n@[simp lemma a : True := trivial\nend A\n", "ERR line 2: unclosed attribute in '@[simp lemma a : True := trivial'"),
    ("namespace A\ntheorem a : True := trivial\n/- unclosed comment\nend A\n", "ERR unclosed block comment in Lean source"),
    ("@[simp]\nsection S\nend S\n", "ERR line 2: dangling attribute before section"),
    ("@[simp]\nnoncomputable section\nend\n", "ERR line 2: dangling attribute before section"),
    ("@[simp]\nmutual\nend\n", "ERR line 2: dangling attribute before mutual"),
    ("noncomputable namespace X\nend X\n", "ERR line 1: invalid modifier 'noncomputable' on namespace"),
    ("namespace\n", "ERR line 1: invalid namespace command: 'namespace'"),
    ("mutual foo\n", "ERR line 1: unexpected name on mutual: 'mutual foo'"),
    ("end\n", "ERR line 1: unmatched 'end' with empty scope stack"),
    ("instance : Foo := theorem\n", "ERR line 1: embedded keyword in anonymous instance: 'instance : Foo := theorem'"),
    ("@[simp] def\n", "ERR line 1: incomplete def declaration: '@[simp] def'"),
    ("private\n", "ERR dangling attributes or modifiers at end of module"),
    ("theorem .a : True\n", "ERR line 1: invalid declaration identifier '.a'"),
    ("namespace A..B\nend A\n", "ERR line 1: invalid namespace command: 'namespace A..B'"),
    ("section A..B\n", "ERR line 1: invalid section name: 'section A..B'"),
    ("end A..B\n", "ERR line 1: invalid end name: 'end A..B'"),
    ("protected foo bar\n", "ERR line 1: attributes or modifiers not followed by a supported declaration: 'protected foo bar'"),
    ("foo theorem bar\n", "ERR line 1: unsupported declaration or scope syntax: 'foo theorem bar'"),
    ("namespace O'Brien\ntheorem x : True := trivial\nend\n", "ERR line 3: anonymous 'end' cannot close named namespace \"O'Brien\""),
    ("namespace C₁\ntheorem t : True := trivial\nend C₁\n", "OK [\"C₁.t\"]"),
    ("namespace ℝ₀\ntheorem t : True := trivial\nend ℝ₀\n", "OK [\"ℝ₀.t\"]"),
    ("noncomputable section A₁\ndef x : Nat := 1\nend A₁\n", "OK [\"x\"]"),
    ("namespace x²\ntheorem t : True := trivial\nend x²\n", "OK [\"x².t\"]"),
    ("namespace A\n  public noncomputable section B₂\n  def y : Nat := 1\n  end B₂\nend A\n", "OK [\"A.y\"]"),
    ("namespace e\u{301}\ntheorem t : True := trivial\nend e\u{301}\n", "ERR line 1: unsupported declaration or scope syntax: 'namespace e\u{301}'"),
    ("namespace a‿b\nend a‿b\n", "ERR line 1: unsupported declaration or scope syntax: 'namespace a‿b'"),
    ("namespace A\n\u{1f}theorem x : True := trivial\nend A\n", "OK [\"A.x\"]"),
    ("namespace A\ntheorem\u{1f}y : True := trivial\nend\u{1f}A\n", "OK [\"A.y\"]"),
    ("@[simp]\u{1f}theorem z : True := trivial\n", "OK [\"z\"]"),
    ("class\u{1f}inductive K : Prop where\n", "OK [\"K\"]"),
    ("namespace A\u{1c}theorem w : True := trivial\u{1d}end A\n", "OK [\"A.w\"]"),
    ("namespace A\n\u{a0}theorem nb : True := trivial\u{3000}\nend A\n", "OK [\"A.nb\"]"),
    ("private₀ theorem x : True := trivial\n", "ERR line 1: unsupported declaration or scope syntax: 'private₀ theorem x : True := trivial'"),
    ("noncomputable₁ def x : Nat := 1\n", "ERR line 1: unsupported declaration or scope syntax: 'noncomputable₁ def x : Nat := 1'"),
    ("foo\ttheorem bar\n", "ERR line 1: unsupported declaration or scope syntax: 'foo\\ttheorem bar'"),
    ("foo 'x\\ theorem bar\n", "ERR line 1: unsupported declaration or scope syntax: \"foo 'x\\\\ theorem bar\""),
    ("foo \"q\" 'x' theorem bar\n", "ERR line 1: unsupported declaration or scope syntax: 'foo \"q\" \\'x\\' theorem bar'"),
    ("\u{feff}theorem x : True := trivial\n", "ERR line 1: unsupported declaration or scope syntax: '\\ufefftheorem x : True := trivial'"),
    ("theorem a b\u{200b} theorem c\n", "ERR line 1: multiple or unsupported commands on one line: 'theorem a b\\u200b theorem c'"),
    ("x\u{a0}theorem\n", "ERR line 1: unsupported declaration or scope syntax: 'x\\xa0theorem'"),
    ("theorem a\u{2028}theorem b : True := trivial\n", "OK [\"a\", \"b\"]"),
    ("\u{7} theorem\n", "ERR line 1: unsupported declaration or scope syntax: '\\x07 theorem'"),
    ("namespace A\ntheorem a : True := trivial\nend\u{a0}B₁\n", "ERR line 3: mismatched 'end B₁': expected 'A', got 'B₁'"),
    ("def₁ x\ntheorem² y\nx₀end\n", "OK []"),
    ("theorem t : end₀ := trivial\n", "OK [\"t\"]"),
    ("instance (priority := 100) namedInst : Foo := x\n", "OK []"),
    ("namespace X\ntheorem _root_.rootThm : True := trivial\nend X\n", "OK [\"X._root_.rootThm\"]"),
    ("namespace X\nprivate theorem p : True := trivial\ntheorem t : True := trivial\nend X\n", "OK [\"X.t\"]"),
    ("namespace X\ntheorem x\u{200b} : True := trivial\nend X\n", "OK [\"X.x\u{200b}\"]"),
];

#[test]
fn inventory_matches_the_python_audit_on_listed_sources() {
    for (source, python) in PYTHON_INVENTORY {
        match (inventory_of(source), python.split_once(' ')) {
            (Ok(names), Some(("OK", want))) => assert_eq!(names, serde_json::from_str::<Vec<String>>(want).unwrap(), "{source:?}"),
            (Err(e), Some(("ERR", want))) => assert_eq!(e.0, want, "{source:?}"),
            (got, _) => panic!("{source:?}: got {got:?}, the Python gave {python:?}"),
        }
    }
}

fn verify_with(root: &Path, out: &str, edit: impl FnOnce(&mut Value)) -> Vec<String> {
    let mut exp = expectation(root);
    edit(&mut exp);
    verify(root, out, &exp).unwrap()
}

const REAL_ONE: &str = "'GleasonReal.real_one' depends on axioms: [propext, Classical.choice,\n Quot.sound]";

/// Each expected error list was recorded from the Python audit on the same files.
#[test]
fn verify_matches_the_python_audit_on_listed_inputs() {
    let root = make_root(&MODULE_SOURCE);
    let want = |s: &str| format!("expectation schema is {s}, want 'gleason_lean_audit.v1'");
    for (value, python) in [
        (json!(null), "None"),
        (json!(true), "True"),
        (json!(["v1", null]), "['v1', None]"),
        (json!({"a": [1, true]}), "{'a': [1, True]}"),
        (json!(2), "2"),
        (json!(1.5), "1.5"),
        (json!(1e16), "1e+16"),
        (json!("x'y"), "\"x'y\""),
    ] {
        assert_eq!(verify_with(&root, &good_output(), |e| e["schema_version"] = value.clone()), vec![want(python)]);
    }
    let errors = verify_with(&root, &good_output(), |e| {
        e.as_object_mut().unwrap().remove("schema_version");
    });
    assert_eq!(errors, vec![want("None")]);

    let out = good_output().replace(REAL_ONE, "'GleasonReal.real_one' depends on axioms:\u{1f}[propext, a\u{a0}b, c\u{200b}d, \u{1f}sorryAx\u{1f}]");
    assert_eq!(verify(&root, &out, &expectation(&root)).unwrap(), vec!["unexpected axioms for GleasonReal.real_one: ['a\\xa0b', 'c\\u200bd', 'sorryAx']"]);

    for (line, python_flags) in [
        ("x\u{2080}error here", false),
        ("error\u{2080}", false),
        ("an_error", false),
        ("ERROR", false),
        ("my.error: boom", true),
        ("\u{1f}error", true),
        ("error'", true),
        ("\u{ab}error\u{bb}", true),
    ] {
        let errors = verify(&root, &(good_output() + line + "\n"), &expectation(&root)).unwrap();
        let want: Vec<String> = if python_flags { vec!["Lean output contains an error line".into()] } else { vec![] };
        assert_eq!(errors, want, "{line:?}");
    }

    let out = good_output().replace("COMPILER_DECL:GleasonRealSphere:GleasonReal.real_one\n", "COMPILER_DECL:GleasonRealSphere:GleasonReal.real_one\u{1f}\n");
    assert_eq!(verify(&root, &out, &expectation(&root)).unwrap(), Vec::<String>::new());

    assert_eq!(verify_with(&root, &good_output(), |e| e["pins"]["lean4/Nope.lean"] = json!(5)), vec!["stale source pin: lean4/Nope.lean"]);
    assert_eq!(
        verify_with(&root, &good_output(), |e| e["pins"]["lean4/GleasonRealSphere.lean"] = json!(null)),
        vec!["stale source pin: lean4/GleasonRealSphere.lean"]
    );

    let dupes = make_root(&with_source(
        "GleasonRealSphere",
        "namespace GleasonReal\nlemma a\u{200b} : True := trivial\nlemma a\u{200b} : True := trivial\nend GleasonReal\n",
    ));
    assert_eq!(
        verify(&dupes, &good_output(), &expectation(&dupes)).unwrap(),
        vec!["inventory error: duplicate declaration names in GleasonRealSphere: ['GleasonReal.a\\u200b']"]
    );

    // A lone carriage return ends a line, as Python's universal newlines read it.
    let cr = make_root(&with_source("GleasonRealSphere", "namespace GleasonReal\n-- c\rlemma real_one : True := trivial\n/- a\rb -/\nend GleasonReal\n"));
    assert_eq!(verify(&cr, &good_output(), &expectation(&cr)).unwrap(), Vec::<String>::new());

    // U+0345 is not a Python word character, so `native_decide` before it is a token;
    // a subscript digit is one, so `sorry₁` is not.
    let scan = make_root(&MODULE_SOURCE);
    write(&scan, "BornGaussRat", "def d : Bool := by native_decide\u{345}\ndef e : Nat := sorry\u{2081}\nimport\u{1f}UnpinnedX\n");
    assert_eq!(
        verify(&scan, &good_output(), &expectation(&scan)).unwrap(),
        vec!["forbidden token: BornGaussRat: native_decide", "unpinned import: BornGaussRat: UnpinnedX"]
    );
}

/// The Python read the Lean output with universal newlines; it passed both of these.
#[test]
fn lean_output_is_read_with_universal_newlines() {
    let root = make_root(&MODULE_SOURCE);
    std::fs::write(root.join(EXPECTATION), serde_json::to_string_pretty(&expectation(&root)).unwrap()).unwrap();
    for (name, text) in [("cr", good_output().replace('\n', "\r")), ("crlf", good_output().replace('\n', "\r\n"))] {
        let out = root.join(format!("out_{name}.txt"));
        std::fs::write(&out, text).unwrap();
        let (summary, ok) = run(&root, &verify_cmd(&out)).unwrap();
        assert!(ok, "{name}: {summary}");
        assert_eq!(summary, "{\n  \"all_passed\": true,\n  \"declarations_checked\": 24,\n  \"errors\": []\n}\n");
    }
}

/// Checks this port adds: the Python audit returned no error for any of these expectations.
#[test]
fn the_expectation_cannot_widen_the_allowlist_or_change_the_module_lists() {
    let root = make_root(&MODULE_SOURCE);
    let sorry = good_output().replace(REAL_ONE, "'GleasonReal.real_one' depends on axioms: [propext, sorryAx]");
    let errors = verify_with(&root, &sorry, |e| e["allowed_axioms"] = json!(["propext", "Classical.choice", "Quot.sound", "sorryAx"]));
    assert_eq!(
        errors,
        vec![
            "expectation allowed_axioms go beyond propext, Classical.choice, Quot.sound: ['sorryAx']",
            "unexpected axioms for GleasonReal.real_one: ['sorryAx']",
        ]
    );
    assert_eq!(verify_with(&root, &good_output(), |e| e["allowed_axioms"] = json!("propext")), vec!["expectation allowed_axioms is not a list of strings"]);
    let errors = verify_with(&root, &good_output(), |e| {
        e.as_object_mut().unwrap().remove("modules");
        e["dependencies"] = json!(["X"]);
    });
    assert_eq!(errors, vec!["expectation modules differ from the audited modules", "expectation dependencies differ from the pinned dependencies"]);
    // Narrowing is allowed, as in the Python: the removed axioms then fail every report.
    let errors = verify_with(&root, &good_output(), |e| e["allowed_axioms"] = json!(["propext"]));
    assert_eq!(errors.len(), 24);
    assert!(has(&errors, "unexpected axioms for GleasonReal.real_one: ['Classical.choice', 'Quot.sound']"));
    // A pin for a path the audit does not pin is stale even with a null digest (the Python let
    // that one through).
    assert_eq!(verify_with(&root, &good_output(), |e| e["pins"]["lean4/Nope.lean"] = json!(null)), vec!["stale source pin: lean4/Nope.lean"]);
}

#[test]
fn usage_errors_are_reported() {
    let parse = |args: &[&str]| parse_args(args.iter().map(|a| a.to_string()));
    assert_eq!(parse(&["inventory"]), Ok((Command::Inventory, None)));
    assert_eq!(parse(&["--root", "r", "emit", "t"]), Ok((Command::Emit { target: "t".into() }, Some(PathBuf::from("r")))));
    assert_eq!(
        parse(&["verify", "--lean-output", "o", "--expectation", "e"]),
        Ok((Command::Verify { lean_output: "o".into(), expectation: "e".into() }, None))
    );
    assert_eq!(parse(&["update", "--lean-output", "o"]), Ok((Command::Update { lean_output: "o".into(), expectation: EXPECTATION.into() }, None)));
    // argparse also takes a value after `=`, splitting at the first one.
    assert_eq!(
        parse(&["--root=r", "verify", "--lean-output=a=b", "--expectation=e"]),
        Ok((Command::Verify { lean_output: "a=b".into(), expectation: "e".into() }, Some(PathBuf::from("r"))))
    );
    assert_eq!(parse(&["verify", "--lean-output="]), Ok((Command::Verify { lean_output: String::new(), expectation: EXPECTATION.into() }, None)));
    assert_eq!(parse(&["emit", "a=b"]), Ok((Command::Emit { target: "a=b".into() }, None)));
    for bad in [
        &[][..],
        &["foo"],
        &["emit"],
        &["emit", "a", "b"],
        &["emit", "t", "--lean-output", "o"],
        &["inventory", "x"],
        &["inventory", "--expectation", "e"],
        &["verify"],
        &["update", "--expectation", "e"],
        &["verify", "--lean-output", "o", "extra"],
        &["verify", "--lean-output"],
        &["verify", "--lean-output", "o", "--bogus"],
        &["verify", "--lean-output=o", "--bogus=1"],
        &["inventory", "--expectation=e"],
        &["emit", "-t"],
    ] {
        assert!(parse(bad).is_err(), "accepted {bad:?}");
    }
}

fn cli(args: &[&str]) -> i32 {
    let out = Proc::new(env!("CARGO_BIN_EXE_gleason-checks")).arg("lean-audit").args(args).output().unwrap();
    out.status.code().unwrap_or(-1)
}

/// The command line, as the Python tests drove `main`: 0 passes, 1 fails, 2 is a usage error.
#[test]
fn command_line_exit_codes() {
    let root = make_root(&MODULE_SOURCE);
    let r = root.to_str().unwrap();
    let out = root.join("audit.txt");
    std::fs::write(&out, good_output()).unwrap();
    let o = out.to_str().unwrap();
    assert_eq!(cli(&["--root", r, "update", "--lean-output", o]), 0);
    assert_eq!(cli(&["verify", "--lean-output", o, "--root", r]), 0);
    assert_eq!(cli(&[&format!("--root={r}"), "verify", &format!("--lean-output={o}")]), 0);
    assert_eq!(cli(&["inventory", "--root", r]), 0);
    let target = root.join("lean4/.audit/GleasonAudit.lean");
    assert_eq!(cli(&["emit", target.to_str().unwrap(), "--root", r]), 0);
    assert!(target.is_file());
    let bad = root.join("bad.txt");
    std::fs::write(&bad, good_output() + "x.lean:1:0: error: boom\n").unwrap();
    assert_eq!(cli(&["verify", "--lean-output", bad.to_str().unwrap(), "--root", r]), 1);
    assert_eq!(cli(&["verify", "--lean-output", root.join("absent.txt").to_str().unwrap(), "--root", r]), 1);
    std::fs::remove_file(root.join(EXPECTATION)).unwrap();
    assert_eq!(cli(&["verify", "--lean-output", o, "--root", r]), 1);
    write(&root, "GleasonRealSphere", "namespace OpenOnly\n");
    assert_eq!(cli(&["inventory", "--root", r]), 1);
    for usage in [&[][..], &["foo"], &["emit"], &["verify"], &["inventory", "--lean-output", o], &["emit", "x", "--lean-output", o], &["verify", "--lean-output"]] {
        assert_eq!(cli(usage), 2, "{usage:?}");
    }
}
