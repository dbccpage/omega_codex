//! Generate bounded exact Rust from the elaborated equations of reviewed Lean definitions.

#[path = "../lean_math/catalog.rs"]
mod catalog;
#[path = "../lean_math/generate.rs"]
mod generate;
#[path = "../lean_math/scan.rs"]
mod scan;

use checks_g02::tempdir::TempDir;
use codex_check_common::sha256_hex;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Debug)]
struct SourceLocation {
    path: &'static str,
    toolchain: &'static str,
}

struct Group {
    module: &'static str,
    sources: &'static [SourceLocation],
    sha256: &'static str,
    output: &'static str,
    rust_module: &'static str,
    rust_path: &'static str,
    values_path: &'static str,
    receipts: &'static [&'static str],
    declarations: &'static [(&'static str, &'static str)],
    samples: u32,
}

// Groups follow the Lean module's dependency order. Paths refer to checked
// editions of the same source. A revision must contain exactly one listed path.
const REVIEWED: &[Group] = &[Group {
    module: "NumberTheory.FermatPrimes",
    sources: &[
        SourceLocation {
            path: "fm/lean/math/number_theory/FermatPrimes.lean",
            toolchain: "fm/lean/math/lean-toolchain",
        },
        SourceLocation {
            path: "fm/lean/math/NumberTheory/FermatPrimes.lean",
            toolchain: "fm/lean/math/lean-toolchain",
        },
        SourceLocation {
            path: "fm/lean/Math/NumberTheory/FermatPrimes.lean",
            toolchain: "fm/lean/Math/lean-toolchain",
        },
    ],
    sha256: "751e80e462ce04c46730ff31bf933b2318dc0b2587040fd4c29aadcf146176e2",
    output: "fermat.rs",
    rust_module: "engine_number_theory::fermat",
    rust_path: "code/rust/math/number_theory/fermat.rs",
    values_path: "code/rust/math/number_theory/fermat_values.tsv",
    receipts: &[
        "code/rust/math/number_theory/fermat_translation.json",
        "code/rust/math/number_theory/fermat_translation_v2.json",
    ],
    declarations: &[
        (
            "OmegaCodex.NumberTheory.FermatPrimes.fermatNum",
            "fermat_num",
        ),
        (
            "OmegaCodex.NumberTheory.FermatPrimes.fermatProd",
            "fermat_product",
        ),
    ],
    samples: 12,
}];

fn output(command: &mut Command) -> Result<Vec<u8>> {
    let result = command.output()?;
    if !result.status.success() {
        return Err(format!(
            "{command:?} exited with {}\n{}{}",
            result.status,
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr),
        )
        .into());
    }
    Ok(result.stdout)
}

fn git(args: &[&str]) -> Result<Vec<u8>> {
    output(Command::new("git").args(args))
}

fn text(bytes: Vec<u8>) -> Result<String> {
    Ok(String::from_utf8(bytes)?.trim_end().to_owned())
}

fn registered_locations_at<'a>(
    revision: &str,
    group: &'a Group,
) -> Result<Vec<&'a SourceLocation>> {
    let mut args = vec![
        "ls-tree",
        "-r",
        "--full-tree",
        "--name-only",
        revision,
        "--",
    ];
    // Literal top-level pathspecs work from any subdirectory of the repository.
    let paths: Vec<_> = group
        .sources
        .iter()
        .map(|source| format!(":(top,literal){}", source.path))
        .collect();
    args.extend(paths.iter().map(String::as_str));
    let found = text(git(&args)?)?;
    Ok(group
        .sources
        .iter()
        .filter(|source| found.lines().any(|file| file == source.path))
        .collect())
}

fn source_at<'a>(revision: &str, group: &'a Group) -> Result<(&'a SourceLocation, Vec<u8>)> {
    let candidates = registered_locations_at(revision, group)?;
    let [source] = candidates.as_slice() else {
        return Err(format!(
            "expected one registered source for {} at {revision}, found {candidates:?}",
            group.module
        )
        .into());
    };
    let path = source.path;
    let bytes = git(&["show", &format!("{revision}:{path}")])?;
    if sha256_hex(&bytes) != group.sha256 {
        return Err(
            format!("source digest for {path} differs from its reviewed definition").into(),
        );
    }
    Ok((*source, bytes))
}

fn lean(dir: &Path) -> Command {
    let mut cmd = Command::new("lean");
    cmd.current_dir(dir).env("LEAN_PATH", dir);
    cmd
}

fn publish_new(stage: &Path, dest: &Path) -> std::io::Result<()> {
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    ))]
    {
        use rustix::fs::{renameat_with, RenameFlags, CWD};
        Ok(renameat_with(
            CWD,
            stage,
            CWD,
            dest,
            RenameFlags::NOREPLACE,
        )?)
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        use windows_sys::Win32::Storage::FileSystem::MoveFileExW;
        let invalid_path = || std::io::Error::from(std::io::ErrorKind::InvalidInput);
        let parent = dest
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        // Canonical parents retain Windows' extended-length path prefix.
        let dest = fs::canonicalize(parent)?.join(dest.file_name().ok_or_else(invalid_path)?);
        let wide = |path: &Path| -> std::io::Result<Vec<u16>> {
            let mut units: Vec<_> = path.as_os_str().encode_wide().collect();
            if units.contains(&0) {
                return Err(invalid_path());
            }
            units.push(0);
            Ok(units)
        };
        let source = wide(&fs::canonicalize(stage)?)?;
        let target = wide(&dest)?;
        // Both buffers are NUL-terminated and live through the call. Zero flags refuse replacement.
        if unsafe { MoveFileExW(source.as_ptr(), target.as_ptr(), 0) } == 0 {
            Err(std::io::Error::last_os_error())
        } else {
            Ok(())
        }
    }
    #[cfg(not(any(
        windows,
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "redox"
    )))]
    {
        // Reserve the new name exclusively. Link the complete receipt last so
        // observers can recognize a complete output on these platforms as well.
        let mut names: Vec<_> = fs::read_dir(stage)?
            .map(|entry| entry.map(|e| e.file_name()))
            .collect::<std::io::Result<_>>()?;
        names.sort_by_key(|name| name == "translation.json");
        fs::create_dir(dest)?;
        for (count, name) in names.iter().enumerate() {
            if let Err(error) = fs::hard_link(stage.join(name), dest.join(name)) {
                for installed in &names[..count] {
                    let _ = fs::remove_file(dest.join(installed));
                }
                let _ = fs::remove_dir(dest);
                return Err(error);
            }
        }
        Ok(())
    }
}

fn run() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let command = args.next();
    let options: &[&str] = match command.as_deref() {
        Some("generate") => &["--revision", "--decl", "--out"],
        Some("scan") => &["--revision", "--path", "--root", "--check", "--summary"],
        _ => {
            return Err(concat!(
            "usage: lean_math generate --revision REV --decl QUALIFIED_NAME --out NEW_DIRECTORY\n",
            "       lean_math scan --revision REV --path REPO_PATH [--check INDEX.json]\n",
            "       lean_math scan --revision REV --root DIR [--check CATALOG.jsonl] [--summary REPORT.json]"
        )
            .into())
        }
    };
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        if !options.contains(&flag.as_str()) {
            return Err(format!("unknown option {flag}").into());
        }
        let value = args
            .next()
            .ok_or_else(|| format!("missing value for {flag}"))?;
        if flags.insert(flag.clone(), value).is_some() {
            return Err(format!("duplicate option {flag}").into());
        }
    }
    let flag = |name: &str| {
        flags
            .get(name)
            .map(String::as_str)
            .ok_or_else(|| format!("missing {name}"))
    };
    if command.as_deref() == Some("scan") {
        if let Some(root) = flags.get("--root") {
            if flags.contains_key("--path") {
                return Err("choose exactly one of --root and --path".into());
            }
            return catalog::run(
                flag("--revision")?,
                root,
                flags.get("--check").map(Path::new),
                flags.get("--summary").map(Path::new),
            );
        }
        if flags.contains_key("--summary") {
            return Err("--summary requires --root".into());
        }
        return scan::run(
            flag("--revision")?,
            flag("--path")?,
            flags.get("--check").map(Path::new),
        );
    }
    generate_at(
        flag("--revision")?,
        flag("--decl")?,
        Path::new(flag("--out")?),
    )
}

fn resolve_revision(requested_revision: &str) -> Result<String> {
    text(git(&[
        "rev-parse",
        "--verify",
        "--end-of-options",
        &format!("{requested_revision}^{{commit}}"),
    ])?)
}

struct Compiler {
    pin: String,
    version: String,
    commit: String,
}

impl Compiler {
    fn record(&self) -> serde_json::Value {
        serde_json::json!({"toolchain_path":"lean-toolchain", "pin":self.pin,
            "version":self.version, "git_commit":self.commit})
    }
}

fn compiler_at(revision: &str, dir: &Path) -> Result<Compiler> {
    let pin = text(git(&["show", &format!("{revision}:lean-toolchain")])?)?;
    let version = pin
        .strip_prefix("leanprover/lean4:v")
        .ok_or("expected an official Lean release pin")?;
    fs::write(dir.join("lean-toolchain"), &pin)?;
    let actual = text(output(lean(dir).arg("--short-version"))?)?;
    if actual != version {
        return Err(format!("revision requires Lean {version}, found {actual}").into());
    }
    let compiler = text(output(lean(dir).arg("--githash"))?)?;
    Ok(Compiler {
        pin,
        version: actual,
        commit: compiler,
    })
}

fn compile_reviewed(dir: &Path, group: &Group, source: &[u8]) -> Result<()> {
    let module = std::path::PathBuf::from(group.module.replace('.', "/")).with_extension("lean");
    let source_file = dir.join(&module);
    fs::create_dir_all(source_file.parent().ok_or("missing module directory")?)?;
    fs::write(source_file, source)?;
    let sysroot = text(output(lean(dir).arg("--print-prefix"))?)?;
    let init = Path::new(&sysroot)
        .join("lib/lean/Init.olean")
        .canonicalize()?;
    let deps = text(output(lean(dir).arg("--deps").arg(&module))?)?;
    for dep in deps.lines() {
        if Path::new(dep).canonicalize()? != init {
            return Err(
                format!("dependency {dep} falls outside the standalone Init fragment").into(),
            );
        }
    }
    output(
        lean(dir)
            .arg("-o")
            .arg(module.with_extension("olean"))
            .arg(&module),
    )?;
    Ok(())
}

fn generate_at(requested_revision: &str, requested: &str, dest: &Path) -> Result<()> {
    if dest.try_exists()? {
        return Err(format!("output directory already exists: {}", dest.display()).into());
    }
    let group = REVIEWED
        .iter()
        .find(|g| g.declarations.iter().any(|(name, _)| *name == requested))
        .ok_or_else(|| format!("unsupported or unreviewed declaration {requested}"))?;
    let revision = resolve_revision(requested_revision)?;
    let (location, source) = source_at(&revision, group)?;
    let source_pin_path = text(git(&[
        "ls-tree",
        "--full-tree",
        "--name-only",
        &revision,
        "--",
        &format!(":(top,literal){}", location.toolchain),
    ])?)?;
    let source_pin = if source_pin_path.is_empty() {
        None
    } else {
        Some(text(git(&[
            "show",
            &format!("{revision}:{source_pin_path}"),
        ])?)?)
    };

    let scratch = TempDir::new("lean-math-elaborate-")?;
    let dir = scratch.path().canonicalize()?;
    let compiler = compiler_at(&revision, &dir)?;
    compile_reviewed(&dir, group, &source)?;
    let product = generate::translate(&dir, group, requested)?;
    let receipt = serde_json::json!({
        "revision": revision, "source": location.path, "source_sha256": group.sha256,
        "module": group.module, "toolchain": compiler.pin, "toolchain_path": "lean-toolchain",
        "source_toolchain": source_pin, "source_toolchain_path": location.toolchain,
        "lean_commit": compiler.commit,
        "declarations": product.equations,
        "rust_file": group.output, "rust_sha256": sha256_hex(product.rust.as_bytes()),
        "sample_count": group.samples, "sample_check": "Lean.Kernel.isDefEq",
        "values_sha256": sha256_hex(product.values.as_bytes()),
    });
    let parent = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let stage = TempDir::new_in(parent, ".lean-math-output-")?;
    fs::write(stage.path().join(group.output), product.rust)?;
    fs::write(stage.path().join("values.tsv"), product.values)?;
    fs::write(
        stage.path().join("translation.json"),
        serde_json::to_string_pretty(&receipt)? + "\n",
    )?;
    publish_new(stage.path(), dest)?;
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("lean_math: {error}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn publication_preserves_an_empty_destination_created_during_generation() -> Result<()> {
        let temp = TempDir::new("lean-math-publish-")?;
        let stage = temp.path().join("stage");
        let dest = temp.path().join("requested");
        fs::create_dir(&stage)?;
        fs::write(stage.join("translation.json"), "complete")?;
        fs::create_dir(&dest)?;
        assert!(publish_new(&stage, &dest).is_err());
        assert!(fs::read_dir(&dest)?.next().is_none());
        assert_eq!(
            fs::read_to_string(stage.join("translation.json"))?,
            "complete"
        );
        Ok(())
    }

    #[test]
    #[ignore = "checks rejection with the real Lean compiler"]
    fn rejects_nonstandard_numerals_and_runtime_overrides() -> Result<()> {
        let temp = TempDir::new("lean-math-numeral-")?;
        let dir = temp.path().canonicalize()?;
        fs::write(
            dir.join("lean-toolchain"),
            include_str!("../../../../../lean-toolchain"),
        )?;
        let module = "RuntimeControls";
        fs::write(
            dir.join("RuntimeControls.lean"),
            include_str!("../lean_math/RuntimeControls.lean"),
        )?;
        output(lean(&dir).args(["-o", "RuntimeControls.olean", "RuntimeControls.lean"]))?;
        const CONTROLS: &[(&[(&str, &str)], &str)] = &[
            (
                &[("RuntimeControls.PlainNumeral.value", "value")],
                "nonstandard Nat numeral",
            ),
            (
                &[("RuntimeControls.overridden", "value")],
                "another runtime implementation",
            ),
            (
                &[("RuntimeControls.HiddenNumeral.value", "value")],
                "nonstandard Nat numeral",
            ),
            (
                &[("RuntimeControls.HiddenAdd.value", "value")],
                "nonstandard Nat arithmetic",
            ),
            (
                &[("RuntimeControls.HiddenMul.value", "value")],
                "nonstandard Nat arithmetic",
            ),
            (
                &[("RuntimeControls.HiddenPow.value", "value")],
                "nonstandard Nat arithmetic",
            ),
            (
                &[("RuntimeControls.AliasedNumeral.value", "value")],
                "nonstandard Nat numeral",
            ),
            (
                &[("RuntimeControls.AliasedAdd.value", "value")],
                "nonstandard Nat arithmetic",
            ),
            (
                &[("RuntimeControls.GlobalRewrite.value", "value")],
                "another runtime implementation",
            ),
            (
                &[("RuntimeControls.LocalRewrite.value", "value")],
                "compiled sample differs from kernel evaluation",
            ),
        ];
        for &(declarations, diagnosis) in CONTROLS {
            let group = Group {
                module,
                declarations,
                ..REVIEWED[0]
            };
            let error = generate::translate(&dir, &group, declarations[0].0)
                .err()
                .ok_or("export unexpectedly accepted the control")?;
            assert!(error.to_string().contains(diagnosis), "{error}");
        }
        Ok(())
    }

    #[test]
    #[ignore = "invokes the Lean compiler pinned at the receipt revision"]
    fn replay_fermat_translation() -> Result<()> {
        let checked = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../math/number_theory");
        for name in ["fermat_translation.json", "fermat_translation_v2.json"] {
            let receipt = fs::read(checked.join(name))?;
            let data: serde_json::Value = serde_json::from_slice(&receipt)?;
            let temp = TempDir::new("lean-math-replay-")?;
            let dest = temp.path().join("generated");
            generate_at(
                data["revision"]
                    .as_str()
                    .ok_or("missing receipt revision")?,
                "OmegaCodex.NumberTheory.FermatPrimes.fermatProd",
                &dest,
            )?;
            assert_eq!(
                fs::read(dest.join("fermat.rs"))?,
                fs::read(checked.join("fermat.rs"))?,
                "{name}"
            );
            assert_eq!(
                fs::read(dest.join("values.tsv"))?,
                fs::read(checked.join("fermat_values.tsv"))?,
                "{name}"
            );
            assert_eq!(fs::read(dest.join("translation.json"))?, receipt, "{name}");
        }
        Ok(())
    }
}
