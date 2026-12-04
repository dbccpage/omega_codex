//! Check Sutherland's independent challenge against the full compact GRH proof export.
use rh_kernels::grh_contract::{
    authenticate, verify_comparison, Artifact, CHALLENGE, ENDPOINTS, KERNEL_REVISION, SOLUTION,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::env;
use std::error::Error;
use std::ffi::OsString;
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

type Result<T> = std::result::Result<T, Box<dyn Error + Send + Sync>>;

const USAGE: &str = "check_grh --kernel-source DIR --challenge FILE --solution FILE [--jobs N] [--kernel-sha256 HEX]\n\
    DIR is a clean checkout of leanprover/con-ron at 3f22699b8fd370f97fa9a784f7df7c5decf8e100.\n\
    On a Unix host with /dev/fd, supply the expanded files challenge.ndjson and compact-solution.ndjson from\n\
    https://math.mit.edu/~drew/shortgrh/. Keep the inputs read-only during verification.\n\
    By default a fresh target builds the Git-pinned sources with the local Cargo/Rust toolchain.\n\
    To reuse CARGO_TARGET_DIR, supply the executable SHA-256 from a prior trusted build.\n\
    Successful verification prints a JSON receipt. The default is four kernel workers.";

struct Inputs {
    kernel: PathBuf,
    challenge: PathBuf,
    solution: PathBuf,
    jobs: usize,
    kernel_sha256: Option<String>,
}

fn arguments() -> Result<Option<Inputs>> {
    let mut args = env::args_os().skip(1);
    let mut options = BTreeMap::new();
    while let Some(raw) = args.next() {
        let key = raw.to_str().ok_or("invalid option")?;
        if matches!(key, "-h" | "--help") {
            println!("{USAGE}");
            return Ok(None);
        }
        if !matches!(
            key,
            "--kernel-source" | "--challenge" | "--solution" | "--jobs" | "--kernel-sha256"
        ) {
            return Err(format!("unknown option {key}\n{USAGE}").into());
        }
        let value = args
            .next()
            .ok_or_else(|| format!("missing value for {key}"))?;
        if options.insert(key.to_owned(), value).is_some() {
            return Err(format!("repeated option {key}").into());
        }
    }
    let jobs = options
        .remove("--jobs")
        .unwrap_or_else(|| OsString::from("4"));
    let jobs = jobs
        .to_str()
        .and_then(|n| n.parse::<usize>().ok())
        .filter(|n| *n > 0)
        .ok_or("--jobs must be a positive integer")?;
    let kernel_sha256 = options
        .remove("--kernel-sha256")
        .map(|value| {
            let hex = value.into_string().map_err(|_| "invalid SHA-256")?;
            if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("--kernel-sha256 requires 64 hexadecimal digits");
            }
            Ok(hex.to_ascii_lowercase())
        })
        .transpose()?;
    let mut path = |key: &str| -> Result<PathBuf> {
        Ok(options
            .remove(key)
            .ok_or_else(|| format!("missing {key}\n{USAGE}"))?
            .into())
    };
    Ok(Some(Inputs {
        kernel: path("--kernel-source")?,
        challenge: path("--challenge")?,
        solution: path("--solution")?,
        jobs,
        kernel_sha256,
    }))
}

fn git(source: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let output = Command::new("git")
        .args(["--no-replace-objects", "-C"])
        .arg(source)
        .args(args)
        .output()?;
    if !output.status.success() {
        return Err(format!("git failed: {}", String::from_utf8_lossy(&output.stderr)).into());
    }
    Ok(output.stdout)
}

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Result<Self> {
        let nonce = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let dir = env::temp_dir().join(format!("omega-grh-kernel-{}-{nonce}", std::process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn build_kernel(source: &Path, scratch: &Path, cached: bool) -> Result<PathBuf> {
    let revision = git(source, &["rev-parse", "HEAD"])?;
    if std::str::from_utf8(&revision)?.trim() != KERNEL_REVISION {
        return Err(format!("expected con-ron revision {KERNEL_REVISION}").into());
    }
    let changes = git(
        source,
        &[
            "status",
            "--porcelain=v1",
            "--untracked-files=all",
            "--ignored=matching",
            "--",
            "Cargo.toml",
            "Cargo.lock",
            "crates",
            ".cargo",
            "rust-toolchain",
            "rust-toolchain.toml",
        ],
    )?;
    if !changes.is_empty() {
        return Err("con-ron build sources differ from the pinned checkout".into());
    }
    // Start from the immutable Git objects for a fresh build. Explicitly pinned
    // binary reuse can use the source checkout and its normal Cargo target.
    let mut cargo = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    cargo.args([
        "build",
        "--release",
        "--locked",
        "--package",
        "con-ron",
        "--bin",
        "con-ron",
        "--message-format=json-render-diagnostics",
    ]);
    if cached {
        cargo.current_dir(source);
    } else {
        let archive = scratch.join("sources.tar");
        let status = Command::new("git")
            .args(["--no-replace-objects", "-C"])
            .arg(source)
            .args(["archive", "--format=tar", "-o"])
            .arg(&archive)
            .args([
                KERNEL_REVISION,
                "--",
                "Cargo.toml",
                "Cargo.lock",
                "crates",
                "LICENSE",
            ])
            .status()?;
        if !status.success() {
            return Err("could not extract the pinned kernel sources from Git".into());
        }
        let status = Command::new("tar")
            .arg("-xf")
            .arg(&archive)
            .arg("-C")
            .arg(scratch)
            .status()?;
        if !status.success() {
            return Err("could not unpack the pinned kernel sources".into());
        }
        fs::remove_file(archive)?;
        cargo
            .current_dir(scratch)
            .arg("--target-dir")
            .arg(scratch.join("target"));
    }
    let output = cargo.stderr(Stdio::inherit()).output()?;
    if !output.status.success() {
        return Err(format!("pinned con-ron build failed ({})", output.status).into());
    }
    // Cargo reports the actual executable even with a custom target directory or profile layout.
    for line in std::str::from_utf8(&output.stdout)?.lines() {
        let message: Value = serde_json::from_str(line)?;
        if message["reason"] == "compiler-artifact"
            && message["target"]["name"] == "con-ron"
            && message["target"]["kind"] == json!(["bin"])
        {
            if let Some(path) = message["executable"].as_str() {
                return Ok(PathBuf::from(path));
            }
        }
    }
    Err("Cargo did not report the con-ron executable".into())
}

fn open_export(path: &Path, artifact: &Artifact) -> Result<File> {
    let mut options = File::options();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // A FIFO with no writer must fail the regular-file test without hanging.
        options.custom_flags(libc::O_NONBLOCK);
    }
    let file = options
        .open(path)
        .map_err(|error| format!("{}: {error}", path.display()))?;
    let metadata = file.metadata()?;
    if !metadata.is_file() {
        return Err(format!("{} must be an expanded regular file", artifact.name).into());
    }
    if metadata.len() != artifact.bytes {
        return Err(format!("{} must contain {} bytes", artifact.name, artifact.bytes).into());
    }
    Ok(file)
}

#[cfg(unix)]
fn compare(mut command: Command, mut challenge: File, mut solution: File) -> Result<Output> {
    use std::io::Seek;
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::MetadataExt;
    use std::os::unix::process::CommandExt;

    // Bind the checker to the opened inodes even if the original paths are renamed.
    // On these read-only inputs, verify size and change timestamps through the kernel run.
    fn stamp(file: &File) -> io::Result<(u64, u64, u64, i64, i64, i64, i64)> {
        let m = file.metadata()?;
        Ok((
            m.dev(),
            m.ino(),
            m.len(),
            m.mtime(),
            m.mtime_nsec(),
            m.ctime(),
            m.ctime_nsec(),
        ))
    }
    let before = (stamp(&challenge)?, stamp(&solution)?);
    authenticate(&mut challenge, &CHALLENGE)?;
    authenticate(&mut solution, &SOLUTION)?;
    challenge.rewind()?;
    solution.rewind()?;

    let fds = [challenge.as_raw_fd(), solution.as_raw_fd()];
    command.args(fds.map(|fd| format!("/dev/fd/{fd}")));
    // SAFETY: fcntl is async-signal-safe. Both File objects stay open through the
    // child process. Only the child inherits the two descriptors across exec.
    unsafe {
        command.pre_exec(move || {
            for fd in fds {
                if libc::fcntl(fd, libc::F_SETFD, 0) == -1 {
                    return Err(io::Error::last_os_error());
                }
            }
            Ok(())
        });
    }
    let output = command.output()?;
    if before != (stamp(&challenge)?, stamp(&solution)?) {
        return Err("a proof export changed during authentication or replay".into());
    }
    Ok(output)
}

#[cfg(not(unix))]
fn compare(_: Command, _: File, _: File) -> Result<Output> {
    Err("use a Unix host with /dev/fd for descriptor-bound con-ron replay".into())
}

fn run() -> Result<()> {
    let Some(args) = arguments()? else {
        return Ok(());
    };
    if !cfg!(unix) {
        return Err("use a Unix host with /dev/fd for descriptor-bound con-ron replay".into());
    }
    let challenge = open_export(&args.challenge, &CHALLENGE)?;
    let solution = open_export(&args.solution, &SOLUTION)?;
    let scratch = Scratch::new()?;
    let kernel = build_kernel(&args.kernel, &scratch.0, args.kernel_sha256.is_some())?;
    // Execute the copy whose digest is checked, independently of the Cargo target path.
    let executable = scratch.0.join("checker");
    fs::copy(kernel, &executable)?;
    let mut hash = Sha256::new();
    io::copy(&mut File::open(&executable)?, &mut hash)?;
    let binary_hash = format!("{:x}", hash.finalize());
    if args
        .kernel_sha256
        .as_ref()
        .is_some_and(|expected| expected != &binary_hash)
    {
        return Err(format!("unexpected con-ron executable SHA-256: {binary_hash}").into());
    }
    let mut command = Command::new(executable);
    command.args([
        "--verified",
        &format!("--jobs={}", args.jobs),
        "--compare",
        "--",
    ]);
    let output = compare(command, challenge, solution)?;
    verify_comparison(output.status.success(), &output.stdout, &output.stderr)?;

    let export = |a: Artifact| json!({"file": a.name, "bytes": a.bytes, "sha256": a.sha256, "declarations": a.declarations});
    let receipt = json!({
        "schema": "grh-compact-rust-comparison-v1",
        "kernel": {"source": "leanprover/con-ron", "revision": KERNEL_REVISION,
                   "binary_sha256": binary_hash, "mode": "verified-compare"},
        "jobs": args.jobs, "challenge": export(CHALLENGE), "solution": export(SOLUTION),
        "justified_theorems": ENDPOINTS,
    });
    println!("{}", serde_json::to_string_pretty(&receipt)?);
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("check_grh: {error}");
        std::process::exit(1);
    }
}
