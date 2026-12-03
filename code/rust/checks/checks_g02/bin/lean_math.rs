//! Generate bounded exact Rust from the elaborated equations of reviewed Lean definitions.

#[path = "../lean_math/generate.rs"]
mod generate;

use checks_g02::tempdir::TempDir;
use codex_check_common::sha256_hex;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Group {
    module: &'static str,
    sources: &'static [&'static str],
    sha256: &'static str,
    output: &'static str,
    declarations: &'static [(&'static str, &'static str)],
    samples: u32,
}

// Groups follow the Lean module's dependency order. Paths refer to checked
// editions of the same source. A revision must contain exactly one listed path.
const REVIEWED: &[Group] = &[Group {
    module: "NumberTheory.FermatPrimes",
    sources: &[
        "fm/lean/math/number_theory/FermatPrimes.lean",
        "fm/lean/math/NumberTheory/FermatPrimes.lean",
    ],
    sha256: "751e80e462ce04c46730ff31bf933b2318dc0b2587040fd4c29aadcf146176e2",
    output: "fermat.rs",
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

fn source_at<'a>(revision: &str, group: &'a Group) -> Result<(&'a str, Vec<u8>)> {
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
        .map(|p| format!(":(top,literal){p}"))
        .collect();
    args.extend(paths.iter().map(String::as_str));
    let found = text(git(&args)?)?;
    let candidates: Vec<_> = group
        .sources
        .iter()
        .copied()
        .filter(|path| found.lines().any(|file| file == *path))
        .collect();
    let [path] = candidates.as_slice() else {
        return Err(format!(
            "expected one registered source for {} at {revision}, found {candidates:?}",
            group.module
        )
        .into());
    };
    let bytes = git(&["show", &format!("{revision}:{path}")])?;
    if sha256_hex(&bytes) != group.sha256 {
        return Err(
            format!("source digest for {path} differs from its reviewed definition").into(),
        );
    }
    Ok((*path, bytes))
}

fn lean(dir: &Path) -> Command {
    let mut cmd = Command::new("lean");
    cmd.current_dir(dir).env("LEAN_PATH", dir);
    cmd
}

fn run() -> Result<()> {
    let mut args = std::env::args().skip(1);
    if args.next().as_deref() != Some("generate") {
        return Err(
            "usage: lean_math generate --revision REV --decl QUALIFIED_NAME --out NEW_DIRECTORY"
                .into(),
        );
    }
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        if !matches!(flag.as_str(), "--revision" | "--decl" | "--out") {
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
    generate_at(
        flag("--revision")?,
        flag("--decl")?,
        Path::new(flag("--out")?),
    )
}

fn generate_at(requested_revision: &str, requested: &str, dest: &Path) -> Result<()> {
    if dest.try_exists()? {
        return Err(format!("output directory already exists: {}", dest.display()).into());
    }
    let group = REVIEWED
        .iter()
        .find(|g| g.declarations.iter().any(|(name, _)| *name == requested))
        .ok_or_else(|| format!("unsupported or unreviewed declaration {requested}"))?;
    let revision = text(git(&[
        "rev-parse",
        "--verify",
        "--end-of-options",
        &format!("{requested_revision}^{{commit}}"),
    ])?)?;
    let pin = text(git(&["show", &format!("{revision}:lean-toolchain")])?)?;
    let version = pin
        .strip_prefix("leanprover/lean4:v")
        .ok_or("expected an official Lean release pin")?;
    let (path, source) = source_at(&revision, group)?;

    let scratch = TempDir::new("lean-math-elaborate-")?;
    let dir = scratch.path().canonicalize()?;
    fs::write(dir.join("lean-toolchain"), &pin)?;
    let actual = text(output(lean(&dir).arg("--short-version"))?)?;
    if actual != version {
        return Err(format!("revision requires Lean {version}, found {actual}").into());
    }
    let compiler = text(output(lean(&dir).arg("--githash"))?)?;
    let module = std::path::PathBuf::from(group.module.replace('.', "/")).with_extension("lean");
    let source_file = dir.join(&module);
    fs::create_dir_all(source_file.parent().ok_or("missing module directory")?)?;
    fs::write(source_file, source)?;
    let sysroot = text(output(lean(&dir).arg("--print-prefix"))?)?;
    let init = Path::new(&sysroot)
        .join("lib/lean/Init.olean")
        .canonicalize()?;
    let deps = text(output(lean(&dir).arg("--deps").arg(&module))?)?;
    for dep in deps.lines() {
        if Path::new(dep).canonicalize()? != init {
            return Err(
                format!("dependency {dep} falls outside the standalone Init fragment").into(),
            );
        }
    }
    output(
        lean(&dir)
            .arg("-o")
            .arg(module.with_extension("olean"))
            .arg(&module),
    )?;
    let product = generate::translate(&dir, group, requested)?;
    let receipt = serde_json::json!({
        "revision": revision, "source": path, "source_sha256": group.sha256,
        "module": group.module, "toolchain": pin, "lean_commit": compiler,
        "declarations": product.equations,
        "rust_file": group.output, "rust_sha256": sha256_hex(product.rust.as_bytes()),
        "sample_count": group.samples, "values_sha256": sha256_hex(product.values.as_bytes()),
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
    fs::rename(stage.path(), dest)?;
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
    #[ignore = "invokes the Lean compiler pinned at the receipt revision"]
    fn replay_fermat_translation() -> Result<()> {
        let checked = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../math/number_theory");
        let receipt = fs::read(checked.join("fermat_translation.json"))?;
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
            fs::read(checked.join("fermat.rs"))?
        );
        assert_eq!(
            fs::read(dest.join("values.tsv"))?,
            fs::read(checked.join("fermat_values.tsv"))?
        );
        assert_eq!(fs::read(dest.join("translation.json"))?, receipt);
        Ok(())
    }
}
