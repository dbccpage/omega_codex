use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, error::Error, fs, path::Path};

pub type Hashes = BTreeMap<String, String>;

pub fn source_hashes(root: &Path) -> Result<Hashes, Box<dyn Error>> {
    let mut hashes = BTreeMap::new();
    let mut directories = vec![root.to_path_buf()];
    while let Some(directory) = directories.pop() {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            let name = entry.file_name();
            if matches!(
                name.to_str(),
                Some("evidence" | ".git" | "__pycache__" | ".lake" | "target")
            ) {
                continue;
            }
            let path = entry.path();
            if entry.file_type()?.is_dir() {
                directories.push(path);
            } else if path.is_file() {
                let relative = path.strip_prefix(root)?;
                let extension = path.extension().and_then(|ext| ext.to_str());
                if matches!(
                    extension,
                    Some("py" | "rs" | "toml" | "lock" | "lean" | "md" | "json")
                ) || relative == Path::new(".gitattributes")
                    || (extension == Some("yml")
                        && relative.parent() == Some(Path::new(".github/workflows")))
                {
                    let key = relative
                        .to_str()
                        .ok_or("Non-Unicode source path")?
                        .replace('\\', "/");
                    hashes.insert(key, format!("{:x}", Sha256::digest(fs::read(path)?)));
                }
            }
        }
    }
    Ok(hashes)
}

pub fn compare(path: &Path, hashes: &Hashes) -> Result<(), Box<dyn Error>> {
    #[derive(serde::Deserialize)]
    struct Receipt {
        sha256: Hashes,
    }
    let previous: Receipt = serde_json::from_slice(&fs::read(path)?)?;
    let mismatch: std::collections::BTreeSet<_> = previous
        .sha256
        .keys()
        .chain(hashes.keys())
        .filter(|key| previous.sha256.get(*key) != hashes.get(*key))
        .collect();
    if !mismatch.is_empty() {
        let names: Vec<_> = mismatch.into_iter().map(String::as_str).collect();
        return Err(format!("Receipt source drift: {}", names.join(", ")).into());
    }
    Ok(())
}

#[derive(serde::Serialize)]
pub struct CommandResult {
    pub command: Vec<String>,
    pub exit_code: i32,
    pub output: String,
}

pub fn record(
    path: &Path,
    commands: &[CommandResult],
    markdown_files: usize,
    hashes: &Hashes,
    outputs: &BTreeMap<String, String>,
) -> Result<(), Box<dyn Error>> {
    if let Some(parent) = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
    {
        fs::create_dir_all(parent)?;
    }
    // The final create is exclusive so an existing receipt cannot be overwritten.
    fs::create_dir(path)?;
    for (name, report) in outputs {
        fs::write(path.join(name), report)?;
    }
    let receipt = serde_json::json!({
        "commands": commands,
        "markdown_files": markdown_files,
        "links": "active paths and anchors; frozen archives excluded",
        "sha256": hashes,
    });
    fs::write(
        path.join("verification.json"),
        format!("{}\n", serde_json::to_string_pretty(&receipt)?),
    )?;
    Ok(())
}
